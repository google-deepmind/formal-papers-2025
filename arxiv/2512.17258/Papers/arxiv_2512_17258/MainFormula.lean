module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Nobuaki Obata,
   Aditya Purwa Santika, "Quadratic Embedding Constants of Corona Graphs", arXiv:2512.17258,
   https://arxiv.org/abs/2512.17258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17258.LagrangeReduction

/-!
# Spectral Partition, Resolvent Reduction, and Main Formula for $\mathrm{QEC}(G \odot H)$

This module formalizes the three-part partition $\Gamma_1 \cup \Gamma_2 \cup \Gamma_3$ of the QEC
Lagrange multiplier spectrum of a corona graph $G \odot H$, the resolvent reduction of the basic
stationary equations away from $-\mathrm{ev}(A_H) - 2$, the exact evaluation
$\max(\Gamma_1 \cup \Gamma_2) = \psi_{H*}^{-1}(\mathrm{QEC}(G))$, the provisional maximum formula
incorporating $\gamma_3 = \sup \Gamma_3 \in [-\infty, +\infty)$, the main sufficient conditions
yielding $\mathrm{QEC}(G \odot H) = \psi_{H*}^{-1}(\mathrm{QEC}(G))$, and the induced-$P_3$
characterization of $\min \mathrm{ev}(A_H) > -\sqrt{2}$ for Ferdi, Edy Tri Baskoro, Nobuaki Obata,
and Aditya Purwa Santika, *Quadratic Embedding Constants of Corona Graphs*
(`FBOS_QEC_CoronaGraph_20251219.tex`, Subsections 4.2 and 4.3).

## Main declarations

- **Three-part spectral partition**: `Papers.arxiv_2512_17258.coronaGamma1`,
  `Papers.arxiv_2512_17258.coronaGamma2`, `Papers.arxiv_2512_17258.coronaGamma3`,
  `Papers.arxiv_2512_17258.notMem_coronaOmegaPoles_of_neg_two_sub_notMem`,
  `Papers.arxiv_2512_17258.mem_coronaOmegaZeroSet_iff_of_neg_two_sub_notMem`,
  `Papers.arxiv_2512_17258.disjoint_coronaGamma1_coronaGamma2`,
  `Papers.arxiv_2512_17258.disjoint_coronaGamma1_coronaGamma3`,
  `Papers.arxiv_2512_17258.disjoint_coronaGamma2_coronaGamma3`,
  `Papers.arxiv_2512_17258.qecLagrangeSpectrum_corona_eq_union_coronaGamma`,
  `Papers.arxiv_2512_17258.finite_coronaGamma1`,
  `Papers.arxiv_2512_17258.finite_coronaGamma2`,
  `Papers.arxiv_2512_17258.finite_coronaGamma3`,
  `Papers.arxiv_2512_17258.isGreatest_union_coronaGamma_qec_corona`,
  `Papers.arxiv_2512_17258.qec_corona_eq_sSup_union_coronaGamma`.
- **Resolvent reduction & $\Gamma_1, \Gamma_2$**:
  `Papers.arxiv_2512_17258.IsCoronaResolventSolution`,
  `Papers.arxiv_2512_17258.isCoronaResolventSolution_def`,
  `Papers.arxiv_2512_17258.isCoronaResolventSolution_iff`,
  `Papers.arxiv_2512_17258.isCoronaBasicSolution_iff_isCoronaResolventSolution`,
  `Papers.arxiv_2512_17258.isCoronaBasicSolution_iff_isCoronaResolventSolution_of_notMem`,
  `Papers.arxiv_2512_17258.connected_coronaGamma1_union_coronaGamma2_eq`,
  `Papers.arxiv_2512_17258.connected_coronaGamma1_union_coronaGamma2_eq_det`,
  `Papers.arxiv_2512_17258.connected_coronaGamma1_eq`,
  `Papers.arxiv_2512_17258.connected_coronaGamma1_eq_notMem_coronaOmegaZeroSet`,
  `Papers.arxiv_2512_17258.connected_coronaGamma1_eq_det`,
  `Papers.arxiv_2512_17258.connected_nonempty_coronaGamma1`,
  `Papers.arxiv_2512_17258.connected_isGreatest_coronaGamma1`,
  `Papers.arxiv_2512_17258.connected_sSup_coronaGamma1`,
  `Papers.arxiv_2512_17258.le_coronaLambdaStar_of_mem_coronaGamma2`,
  `Papers.arxiv_2512_17258.connected_isGreatest_coronaGamma1_union_coronaGamma2`,
  `Papers.arxiv_2512_17258.connected_sSup_coronaGamma1_union_coronaGamma2`, and
  `connected_coronaPsiInv_neg_one_le_sSup_coronaGamma1_union_coronaGamma2`.
- **Provisional & main formulas**: `Papers.arxiv_2512_17258.coronaGamma3Sup`,
  `Papers.arxiv_2512_17258.coronaGamma3Sup_eq_bot_iff`,
  `Papers.arxiv_2512_17258.coronaGamma3Sup_of_nonempty`,
  `Papers.arxiv_2512_17258.connected_coe_qec_corona_eq_max_coronaGamma3Sup`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_max_sSup_coronaGamma3`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_coronaGamma3_eq_empty`,
  `Papers.arxiv_2512_17258.le_neg_sInf_sub_two_of_mem_coronaGamma3`,
  `Papers.arxiv_2512_17258.coronaGamma3Sup_le`,
  `Papers.arxiv_2512_17258.sSup_coronaGamma3_le`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_inter_Ici_eq_empty`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_neg_two_le_sInf_of_nonneg`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_neg_sqrt_two_lt_sInf`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_lt_sInf`.
- **Cluster-graph characterization & witness**:
  `Papers.arxiv_2512_17258.sInf_spectrum_adjMatrix_mul_sum_sq_le_dotProduct`,
  `Papers.arxiv_2512_17258.sInf_spectrum_adjMatrix_pathGraph_three`,
  `Papers.arxiv_2512_17258.isEmpty_pathGraph_three_embedding_iff_equivalence`,
  `neg_sqrt_two_lt_sInf_spectrum_adjMatrix_iff_isEmpty_pathGraph_three_embedding`,
  `Papers.arxiv_2512_17258.neg_sqrt_two_lt_sInf_spectrum_adjMatrix_iff_equivalence`,
  `sInf_spectrum_adjMatrix_eq_zero_or_neg_one_of_isEmpty_pathGraph_three_embedding`,
  `connected_qec_corona_eq_coronaPsiInv_of_isEmpty_pathGraph_three_embedding`,
  `Papers.arxiv_2512_17258.qec_corona_completeBipartiteGraph_two_three_pathGraph_three`.

## Source correspondence

Corresponds to `FBOS_QEC_CoronaGraph_20251219.tex`:
- Subsection 4.2 (`lines 1434–1802`):
  - `\label{03eqn:def of Gamma1}`,
    `\label{04eqn:our goal divided}`: `Papers.arxiv_2512_17258.coronaGamma1`,
    `Papers.arxiv_2512_17258.coronaGamma2`, `Papers.arxiv_2512_17258.coronaGamma3`,
    `Papers.arxiv_2512_17258.qecLagrangeSpectrum_corona_eq_union_coronaGamma`,
    `Papers.arxiv_2512_17258.isGreatest_union_coronaGamma_qec_corona`,
    `Papers.arxiv_2512_17258.qec_corona_eq_sSup_union_coronaGamma`.
  - `\label{03lem: basic equations under det neq 0}`, `\label{03eqn:main equation (31)}`–
    `\label{03eqn:main equation (34)}`:
    `Papers.arxiv_2512_17258.IsCoronaResolventSolution`,
    `Papers.arxiv_2512_17258.isCoronaBasicSolution_iff_isCoronaResolventSolution`,
    `Papers.arxiv_2512_17258.connected_coronaGamma1_union_coronaGamma2_eq`,
    `Papers.arxiv_2512_17258.connected_coronaGamma1_union_coronaGamma2_eq_det`.
  - `\label{03lem:description Gamma2}`,
    `\label{03eqn:description Gamma2}`: `Papers.arxiv_2512_17258.connected_coronaGamma1_eq`,
    `Papers.arxiv_2512_17258.connected_coronaGamma1_eq_notMem_coronaOmegaZeroSet`,
    `Papers.arxiv_2512_17258.connected_coronaGamma1_eq_det`.
  - `\label{04lem:description Gamma1}`, `\label{03eqn:description max Gamma2}`:
    `Papers.arxiv_2512_17258.connected_nonempty_coronaGamma1`,
    `Papers.arxiv_2512_17258.connected_isGreatest_coronaGamma1`,
    `Papers.arxiv_2512_17258.connected_sSup_coronaGamma1`.
  - `\label{04lem:description Gamma1 and Gamma2}`,
    `\label{03eqn:estimate max Gamma2}`:
    `Papers.arxiv_2512_17258.le_coronaLambdaStar_of_mem_coronaGamma2`,
    `Papers.arxiv_2512_17258.connected_isGreatest_coronaGamma1_union_coronaGamma2`,
    `Papers.arxiv_2512_17258.connected_sSup_coronaGamma1_union_coronaGamma2`,
    `connected_coronaPsiInv_neg_one_le_sSup_coronaGamma1_union_coronaGamma2`.
  - `\label{04prop:preliminary formula with gamma3}`,
    `\label{04eqn:max Gamma3}`: `Papers.arxiv_2512_17258.coronaGamma3Sup`,
    `Papers.arxiv_2512_17258.connected_coe_qec_corona_eq_max_coronaGamma3Sup`,
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_max_sSup_coronaGamma3`,
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_coronaGamma3_eq_empty`,
    `Papers.arxiv_2512_17258.le_neg_sInf_sub_two_of_mem_coronaGamma3`,
    `Papers.arxiv_2512_17258.coronaGamma3Sup_le`,
    `Papers.arxiv_2512_17258.sSup_coronaGamma3_le`.
- Subsection 4.3 (`\label{04subsec:Formula for QEC of corona graph}`, `lines 1806–1976`):
  - `\label{04eqn:preliminary formula for corona graph (00)}`,
    `\label{04prop:preliminary formula for corona graph}`:
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_inter_Ici_eq_empty`.
  - `\label{04thm:min formula (01)}`:
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_neg_two_le_sInf_of_nonneg`.
  - `\label{04thm:min formula (02)}`:
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_neg_sqrt_two_lt_sInf`.
  - `\label{04thm:min formula (03)}`, `\label{04eqn:condition for min ev(AH)}`:
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_coronaPsiInv_of_lt_sInf`.
  - Remark 4.12 (`lines 1960–1976`, in `Papers.arxiv_2512_17258`):
    - `neg_sqrt_two_lt_sInf_spectrum_adjMatrix_iff_isEmpty_pathGraph_three_embedding`,
    - `neg_sqrt_two_lt_sInf_spectrum_adjMatrix_iff_equivalence`,
    - `sInf_spectrum_adjMatrix_eq_zero_or_neg_one_of_isEmpty_pathGraph_three_embedding`,
    - `connected_qec_corona_eq_coronaPsiInv_of_isEmpty_pathGraph_three_embedding`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_17258

open Filter Set SimpleGraph Matrix
open scoped Matrix Topology
/-! ### 1. Three-Part Spectral Partition $\Gamma_1, \Gamma_2, \Gamma_3$ -/
section CoronaPartition
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Nonsingular nonvanishing-$\omega_H$ part $\Gamma_1$ of `(G.corona H).qecLagrangeSpectrum`. -/
noncomputable def coronaGamma1 [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : Set ℝ :=
  {lam ∈ (G.corona H).qecLagrangeSpectrum |
    -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧ coronaOmega H lam ≠ 0}

theorem coronaGamma1_def [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel H.Adj] :
    coronaGamma1 G H = {lam ∈ (G.corona H).qecLagrangeSpectrum |
      -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧ coronaOmega H lam ≠ 0} := by rfl

@[simp, grind =]
theorem mem_coronaGamma1_iff [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {lam : ℝ} :
    lam ∈ coronaGamma1 G H ↔ lam ∈ (G.corona H).qecLagrangeSpectrum ∧
      -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧ coronaOmega H lam ≠ 0 := by rfl

/-- Determinant characterization of membership in `coronaGamma1 G H`. -/
theorem mem_coronaGamma1_iff_det [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {lam : ℝ} :
    lam ∈ coronaGamma1 G H ↔ lam ∈ (G.corona H).qecLagrangeSpectrum ∧
      (H.adjMatrix ℝ + (2 + lam) • 1).det ≠ 0 ∧ coronaOmega H lam ≠ 0 := by
  rw [mem_coronaGamma1_iff, det_adjMatrix_add_two_add_smul_ne_zero_iff]

/-- Nonsingular $\omega_H$-zero part $\Gamma_2$ of `(G.corona H).qecLagrangeSpectrum`. -/
noncomputable def coronaGamma2 [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : Set ℝ :=
  {lam ∈ (G.corona H).qecLagrangeSpectrum |
    -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧ coronaOmega H lam = 0}

theorem coronaGamma2_def [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel H.Adj] :
    coronaGamma2 G H = {lam ∈ (G.corona H).qecLagrangeSpectrum |
      -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧ coronaOmega H lam = 0} := by rfl

@[simp, grind =]
theorem mem_coronaGamma2_iff [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {lam : ℝ} :
    lam ∈ coronaGamma2 G H ↔ lam ∈ (G.corona H).qecLagrangeSpectrum ∧
      -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧ coronaOmega H lam = 0 := by rfl

/-- Determinant characterization of membership in `coronaGamma2 G H`. -/
theorem mem_coronaGamma2_iff_det [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {lam : ℝ} :
    lam ∈ coronaGamma2 G H ↔ lam ∈ (G.corona H).qecLagrangeSpectrum ∧
      (H.adjMatrix ℝ + (2 + lam) • 1).det ≠ 0 ∧ coronaOmega H lam = 0 := by
  rw [mem_coronaGamma2_iff, det_adjMatrix_add_two_add_smul_ne_zero_iff]

/-- Singular part $\Gamma_3$ of `(G.corona H).qecLagrangeSpectrum`. -/
noncomputable def coronaGamma3 [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : Set ℝ :=
  {lam ∈ (G.corona H).qecLagrangeSpectrum | -2 - lam ∈ spectrum ℝ (H.adjMatrix ℝ)}

theorem coronaGamma3_def [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel H.Adj] :
    coronaGamma3 G H =
      {lam ∈ (G.corona H).qecLagrangeSpectrum | -2 - lam ∈ spectrum ℝ (H.adjMatrix ℝ)} := by rfl

@[simp, grind =]
theorem mem_coronaGamma3_iff [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {lam : ℝ} :
    lam ∈ coronaGamma3 G H ↔
      lam ∈ (G.corona H).qecLagrangeSpectrum ∧ -2 - lam ∈ spectrum ℝ (H.adjMatrix ℝ) := by rfl

/-- Determinant characterization of membership in `coronaGamma3 G H`. -/
theorem mem_coronaGamma3_iff_det [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {lam : ℝ} :
    lam ∈ coronaGamma3 G H ↔
      lam ∈ (G.corona H).qecLagrangeSpectrum ∧ (H.adjMatrix ℝ + (2 + lam) • 1).det = 0 := by
  rw [mem_coronaGamma3_iff, ← not_ne_iff, det_adjMatrix_add_two_add_smul_ne_zero_iff, not_not]

/-- Whenever `-2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)`, `lam` is not a pole of `coronaOmega H`. -/
theorem notMem_coronaOmegaPoles_of_neg_two_sub_notMem [DecidableEq V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {lam : ℝ} (h : -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    lam ∉ coronaOmegaPoles H := by
  rw [mem_coronaOmegaPoles_iff]
  exact fun ⟨hm, _⟩ ↦ h (mainEigenvalues_subset_spectrum_adjMatrix H
    (by convert hm using 1; ring))

/-- For `-2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)`,
`lam ∈ coronaOmegaZeroSet H ↔ coronaOmega H lam = 0`. -/
theorem mem_coronaOmegaZeroSet_iff_of_neg_two_sub_notMem [DecidableEq V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] {lam : ℝ} (h : -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    lam ∈ coronaOmegaZeroSet H ↔ coronaOmega H lam = 0 := by
  rw [mem_coronaOmegaZeroSet_iff, and_iff_right (notMem_coronaOmegaPoles_of_neg_two_sub_notMem h)]

/-- `coronaGamma1 G H` and `coronaGamma2 G H` are disjoint. -/
theorem disjoint_coronaGamma1_coronaGamma2 [DecidableEq V₂] (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    Disjoint (coronaGamma1 G H) (coronaGamma2 G H) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2 h2.2.2

/-- `coronaGamma1 G H` and `coronaGamma3 G H` are disjoint. -/
theorem disjoint_coronaGamma1_coronaGamma3 [DecidableEq V₂] (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    Disjoint (coronaGamma1 G H) (coronaGamma3 G H) :=
  Set.disjoint_left.mpr fun _ h1 h3 ↦ h1.2.1 h3.2

/-- `coronaGamma2 G H` and `coronaGamma3 G H` are disjoint. -/
theorem disjoint_coronaGamma2_coronaGamma3 [DecidableEq V₂] (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    Disjoint (coronaGamma2 G H) (coronaGamma3 G H) :=
  Set.disjoint_left.mpr fun _ h2 h3 ↦ h2.2.1 h3.2

private lemma coronaGamma1_union_coronaGamma2_eq_sep [DecidableEq V₂] (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    coronaGamma1 G H ∪ coronaGamma2 G H =
      {lam ∈ (G.corona H).qecLagrangeSpectrum | -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)} := by
  ext lam; simp only [mem_union, mem_coronaGamma1_iff, mem_coronaGamma2_iff, Set.mem_ofPred_eq]
  by_cases h0 : coronaOmega H lam = 0 <;> simp [h0]

/-- Three-part partition `(G.corona H).qecLagrangeSpectrum = Γ₁ ∪ Γ₂ ∪ Γ₃`. -/
theorem qecLagrangeSpectrum_corona_eq_union_coronaGamma [DecidableEq V₂] (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    (G.corona H).qecLagrangeSpectrum =
      coronaGamma1 G H ∪ coronaGamma2 G H ∪ coronaGamma3 G H := by
  rw [coronaGamma1_union_coronaGamma2_eq_sep]
  ext lam; simp only [mem_union, Set.mem_ofPred_eq, mem_coronaGamma3_iff]
  by_cases hev : -2 - lam ∈ spectrum ℝ (H.adjMatrix ℝ) <;> simp [hev]

private lemma finite_qecLagrangeSpectrum_all {V : Type*} [Fintype V] (K : SimpleGraph V) :
    K.qecLagrangeSpectrum.Finite := by
  by_cases h : Nontrivial V
  · exact K.finite_qecLagrangeSpectrum
  · rw [not_nontrivial_iff_subsingleton] at h
    refine Set.Finite.subset Set.finite_empty fun lam ⟨f, mu, hsol⟩ ↦ ?_
    obtain ⟨hsq, hsum⟩ := hsol.mem_qecSphere
    rcases isEmpty_or_nonempty V with _ | ⟨⟨v₀⟩⟩
    · simp at hsq
    · have : Unique V := ⟨⟨v₀⟩, fun v ↦ Subsingleton.elim v v₀⟩
      rw [Fintype.sum_unique] at hsum hsq; simp [hsum] at hsq

/-- `coronaGamma1 G H` is finite for any finite simple graphs `G` and `H`. -/
theorem finite_coronaGamma1 [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : (coronaGamma1 G H).Finite :=
  (finite_qecLagrangeSpectrum_all (G.corona H)).subset fun _ h ↦ h.1

/-- `coronaGamma2 G H` is finite for any finite simple graphs `G` and `H`. -/
theorem finite_coronaGamma2 [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : (coronaGamma2 G H).Finite :=
  (finite_qecLagrangeSpectrum_all (G.corona H)).subset fun _ h ↦ h.1

/-- `coronaGamma3 G H` is finite for any finite simple graphs `G` and `H`. -/
theorem finite_coronaGamma3 [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : (coronaGamma3 G H).Finite :=
  (finite_qecLagrangeSpectrum_all (G.corona H)).subset fun _ h ↦ h.1

/-- When `V₁` is nontrivial, `(G.corona H).qec` is the greatest element of `Γ₁ ∪ Γ₂ ∪ Γ₃`. -/
theorem isGreatest_union_coronaGamma_qec_corona [Nontrivial V₁] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    IsGreatest (coronaGamma1 G H ∪ coronaGamma2 G H ∪ coronaGamma3 G H) (G.corona H).qec := by
  rw [← qecLagrangeSpectrum_corona_eq_union_coronaGamma]
  exact isGreatest_qecLagrangeSpectrum_corona G H

/-- When `V₁` is nontrivial, `(G.corona H).qec` equals `sSup (Γ₁ ∪ Γ₂ ∪ Γ₃)`. -/
theorem qec_corona_eq_sSup_union_coronaGamma [Nontrivial V₁] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    (G.corona H).qec = sSup (coronaGamma1 G H ∪ coronaGamma2 G H ∪ coronaGamma3 G H) := by
  rw [← qecLagrangeSpectrum_corona_eq_union_coronaGamma]
  exact qec_corona_eq_sSup_qecLagrangeSpectrum G H
end CoronaPartition

/-! ### 2. Resolvent Reformulation of the Basic Equations -/

section ResolventEquations
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- A tuple `(ξ₀, ξ, lam, mu)` is a *corona resolvent solution* for `(G, H)` if it satisfies the
resolvent-eliminated stationary, fiber-proportionality, $\omega_H$-weighted zero-sum, and unit-norm
equations for `G.corona H`. -/
def IsCoronaResolventSolution (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (lam mu : ℝ) : Prop := by
  classical
  exact coronaOmega H lam • (G.distanceMatrix ℝ *ᵥ ξ₀) -
      (allOnesMatrix V₁ ℝ *ᵥ ξ₀ + lam • ξ₀) = (mu / 2) • 1 ∧
    (∀ x : V₂, ξ x = (lam * ((H.adjMatrix ℝ + (2 + lam) • 1)⁻¹ *ᵥ 1) x) • ξ₀) ∧
    coronaOmega H lam • (allOnesMatrix V₁ ℝ *ᵥ ξ₀) = 0 ∧
    (∑ i : V₁, ξ₀ i ^ 2) + (∑ x : V₂, ∑ i : V₁, ξ x i ^ 2) = 1

theorem isCoronaResolventSolution_def [DecidableEq V₂] (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [DecidableRel H.Adj] (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (lam mu : ℝ) :
    IsCoronaResolventSolution G H ξ₀ ξ lam mu =
      (coronaOmega H lam • (G.distanceMatrix ℝ *ᵥ ξ₀) -
          (allOnesMatrix V₁ ℝ *ᵥ ξ₀ + lam • ξ₀) = (mu / 2) • 1 ∧
        (∀ x : V₂, ξ x = (lam * ((H.adjMatrix ℝ + (2 + lam) • 1)⁻¹ *ᵥ 1) x) • ξ₀) ∧
        coronaOmega H lam • (allOnesMatrix V₁ ℝ *ᵥ ξ₀) = 0 ∧
        (∑ i : V₁, ξ₀ i ^ 2) + (∑ x : V₂, ∑ i : V₁, ξ x i ^ 2) = 1) := by
  unfold IsCoronaResolventSolution; convert rfl

@[simp, grind =]
theorem isCoronaResolventSolution_iff [DecidableEq V₂] {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [DecidableRel H.Adj] {ξ₀ : V₁ → ℝ} {ξ : V₂ → V₁ → ℝ} {lam mu : ℝ} :
    IsCoronaResolventSolution G H ξ₀ ξ lam mu ↔
      coronaOmega H lam • (G.distanceMatrix ℝ *ᵥ ξ₀) -
          (allOnesMatrix V₁ ℝ *ᵥ ξ₀ + lam • ξ₀) = (mu / 2) • 1 ∧
        (∀ x : V₂, ξ x = (lam * ((H.adjMatrix ℝ + (2 + lam) • 1)⁻¹ *ᵥ 1) x) • ξ₀) ∧
        coronaOmega H lam • (allOnesMatrix V₁ ℝ *ᵥ ξ₀) = 0 ∧
        (∑ i : V₁, ξ₀ i ^ 2) + (∑ x : V₂, ∑ i : V₁, ξ x i ^ 2) = 1 := by
  rw [isCoronaResolventSolution_def]

/-- Whenever `(H.adjMatrix ℝ + (2 + lam) • 1).det ≠ 0`, corona basic solutions coincide with corona
resolvent solutions. -/
theorem isCoronaBasicSolution_iff_isCoronaResolventSolution [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    {ξ₀ : V₁ → ℝ} {ξ : V₂ → V₁ → ℝ} {lam mu : ℝ}
    (hdet : (H.adjMatrix ℝ + (2 + lam) • 1).det ≠ 0) :
    IsCoronaBasicSolution G H ξ₀ ξ lam mu ↔ IsCoronaResolventSolution G H ξ₀ ξ lam mu := by
  rw [isCoronaBasicSolution_iff, isCoronaResolventSolution_iff]
  let M : Matrix V₂ V₂ ℝ := H.adjMatrix ℝ + (2 + lam) • 1
  let w : V₂ → ℝ := M⁻¹ *ᵥ 1
  have hMiM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet.isUnit
  have hMMi : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet.isUnit
  have hom : coronaOmega H lam = 1 + ∑ x : V₂, lam * w x := by
    rw [coronaOmega_eq_one_add_mul_resolvent H hdet, ← Finset.mul_sum]; simp [dotProduct, w, M]
  have hfiber : (∀ x : V₂, lam • ξ₀ = ∑ y : V₂, M x y • ξ y) ↔
      ∀ x : V₂, ξ x = (lam * w x) • ξ₀ := by
    refine ⟨fun h x ↦ funext fun i ↦ ?_, fun h x ↦ funext fun i ↦ ?_⟩
    · have hvec : M *ᵥ (fun y ↦ ξ y i) = (lam * ξ₀ i) • (1 : V₂ → ℝ) := funext fun z ↦ by
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
          (congrFun (h z) i).symm
      have hinv := congrArg (M⁻¹ *ᵥ ·) hvec
      rw [Matrix.mulVec_mulVec, hMiM, Matrix.one_mulVec, Matrix.mulVec_smul] at hinv
      have hx := congrFun hinv x; simp only [Pi.smul_apply, smul_eq_mul, w] at hx ⊢; linarith
    · have hvec : (fun y : V₂ ↦ ξ y i) = (lam * ξ₀ i) • w := funext fun y ↦ by
        have hy := congrFun (h y) i; simp only [Pi.smul_apply, smul_eq_mul] at hy ⊢; linarith
      have hmul : (M *ᵥ fun y ↦ ξ y i) x = lam * ξ₀ i := by
        rw [hvec, Matrix.mulVec_smul, show M *ᵥ w = 1 by
          dsimp [w]; rw [Matrix.mulVec_mulVec, hMMi, Matrix.one_mulVec]]; simp
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        hmul.symm
  have hsum_D (hξ : ∀ x : V₂, ξ x = (lam * w x) • ξ₀) :
      G.distanceMatrix ℝ *ᵥ ξ₀ - allOnesMatrix V₁ ℝ *ᵥ ξ₀ - lam • ξ₀ +
          ∑ x : V₂, G.distanceMatrix ℝ *ᵥ ξ x =
        coronaOmega H lam • (G.distanceMatrix ℝ *ᵥ ξ₀) -
          (allOnesMatrix V₁ ℝ *ᵥ ξ₀ + lam • ξ₀) := by
    simp_rw [hξ, Matrix.mulVec_smul, ← Finset.sum_smul, hom, add_smul, one_smul]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsum_J (hξ : ∀ x : V₂, ξ x = (lam * w x) • ξ₀) :
      ((∑ i : V₁, ξ₀ i) + (∑ x : V₂, ∑ i : V₁, ξ x i) = 0) ↔
        coronaOmega H lam • (allOnesMatrix V₁ ℝ *ᵥ ξ₀) = 0 := by
    have htot : (∑ i : V₁, ξ₀ i) + (∑ x : V₂, ∑ i : V₁, ξ x i) =
        coronaOmega H lam * ∑ i : V₁, ξ₀ i := by
      simp_rw [hξ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hom]; ring
    rw [htot]
    refine ⟨fun h0 ↦ funext fun j ↦ by
      simpa [Matrix.mulVec, dotProduct, allOnesMatrix_apply] using h0, fun h0 ↦ ?_⟩
    rcases isEmpty_or_nonempty V₁ with _ | ⟨⟨j₀⟩⟩
    · simp
    · simpa [Matrix.mulVec, dotProduct, allOnesMatrix_apply] using congrFun h0 j₀
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦
      let h2' := hfiber.mp h2; ⟨hsum_D h2' ▸ h1, h2', (hsum_J h2').mp h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨(hsum_D h2).symm ▸ h1, hfiber.mpr h2, (hsum_J h2).mpr h3, h4⟩⟩

/-- Equivalence between `IsCoronaBasicSolution` and `IsCoronaResolventSolution`
whenever `-2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)`. -/
theorem isCoronaBasicSolution_iff_isCoronaResolventSolution_of_notMem [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    {ξ₀ : V₁ → ℝ} {ξ : V₂ → V₁ → ℝ} {lam mu : ℝ}
    (hev : -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    IsCoronaBasicSolution G H ξ₀ ξ lam mu ↔ IsCoronaResolventSolution G H ξ₀ ξ lam mu :=
  isCoronaBasicSolution_iff_isCoronaResolventSolution
    ((det_adjMatrix_add_two_add_smul_ne_zero_iff H lam).mpr hev)

/-- For connected `G`, `coronaGamma1 G H ∪ coronaGamma2 G H` coincides with the set of multipliers
`lam` with `-2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)` admitting a corona resolvent solution. -/
theorem connected_coronaGamma1_union_coronaGamma2_eq [DecidableEq V₂] {G : SimpleGraph V₁}
    (H : SimpleGraph V₂) [DecidableRel H.Adj] (hG : G.Connected) :
    coronaGamma1 G H ∪ coronaGamma2 G H =
      {lam : ℝ | -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧
        ∃ (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (mu : ℝ),
          IsCoronaResolventSolution G H ξ₀ ξ lam mu} := by
  rw [coronaGamma1_union_coronaGamma2_eq_sep, connected_qecLagrangeSpectrum_corona_eq H hG]; ext lam
  change ((∃ ξ₀ ξ mu, IsCoronaBasicSolution G H ξ₀ ξ lam mu) ∧
      -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)) ↔
    (-2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧
      ∃ ξ₀ ξ mu, IsCoronaResolventSolution G H ξ₀ ξ lam mu)
  exact ⟨fun ⟨⟨ξ₀, ξ, mu, hsol⟩, hev⟩ ↦
      ⟨hev, ξ₀, ξ, mu, (isCoronaBasicSolution_iff_isCoronaResolventSolution_of_notMem hev).mp hsol⟩,
    fun ⟨hev, ξ₀, ξ, mu, hsol⟩ ↦
      ⟨⟨ξ₀, ξ, mu, (isCoronaBasicSolution_iff_isCoronaResolventSolution_of_notMem hev).mpr hsol⟩,
        hev⟩⟩

/-- Determinant form of `connected_coronaGamma1_union_coronaGamma2_eq` for connected `G`. -/
theorem connected_coronaGamma1_union_coronaGamma2_eq_det [DecidableEq V₂] {G : SimpleGraph V₁}
    (H : SimpleGraph V₂) [DecidableRel H.Adj] (hG : G.Connected) :
    coronaGamma1 G H ∪ coronaGamma2 G H = {lam : ℝ | (H.adjMatrix ℝ + (2 + lam) • 1).det ≠ 0 ∧
      ∃ (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (mu : ℝ), IsCoronaResolventSolution G H ξ₀ ξ lam mu} := by
  rw [connected_coronaGamma1_union_coronaGamma2_eq H hG]
  ext lam; exact and_congr_left fun _ ↦ (det_adjMatrix_add_two_add_smul_ne_zero_iff H lam).symm
end ResolventEquations

/-! ### 3. Description of $\Gamma_1$ via $\psi_H$ and the Base Spectrum -/

section DescriptionGamma1
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- For connected `G`, `coronaGamma1 G H` consists of all `lam : ℝ` with
`-2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)`, `coronaOmega H lam ≠ 0`, and
`coronaPsi H lam ∈ G.qecLagrangeSpectrum`. -/
theorem connected_coronaGamma1_eq [DecidableEq V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (hG : G.Connected) :
    coronaGamma1 G H = {lam : ℝ | -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧ coronaOmega H lam ≠ 0 ∧
      coronaPsi H lam ∈ G.qecLagrangeSpectrum} := by
  ext lam; rw [mem_coronaGamma1_iff, Set.mem_ofPred_eq]
  by_cases hcond : -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧ coronaOmega H lam ≠ 0
  · rcases hcond with ⟨hev, hom⟩
    have hspec := Set.ext_iff.mp (connected_qecLagrangeSpectrum_corona_eq H hG) lam
    have hdet := (det_adjMatrix_add_two_add_smul_ne_zero_iff H lam).mpr hev
    have hpsi_eq :=
      coronaPsi_eq_div_coronaOmega H (notMem_coronaOmegaPoles_of_neg_two_sub_notMem hev)
    let w : V₂ → ℝ := (H.adjMatrix ℝ + (2 + lam) • 1)⁻¹ *ᵥ 1
    let K : ℝ := 1 + ∑ x : V₂, (lam * w x) ^ 2
    have hK_pos : 0 < K :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    let s : ℝ := Real.sqrt K
    have hfiber_sq (f : V₁ → ℝ) : ∑ x : V₂, ∑ i : V₁, ((lam * w x) • f) i ^ 2 =
        (∑ x : V₂, (lam * w x) ^ 2) * ∑ i : V₁, f i ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp; ring
    refine ⟨fun ⟨hmem, _, _⟩ ↦ ⟨hev, hom, ?_⟩, fun ⟨_, _, hpsi⟩ ↦ ⟨?_, hev, hom⟩⟩
    · obtain ⟨ξ₀, ξ, mu, hbasic⟩ := hspec.mp hmem
      obtain ⟨h1, h2, h3, h4⟩ := isCoronaResolventSolution_iff.mp
        ((isCoronaBasicSolution_iff_isCoronaResolventSolution hdet).mp hbasic)
      have hJ0 : allOnesMatrix V₁ ℝ *ᵥ ξ₀ = 0 := (smul_eq_zero.mp h3).resolve_left hom
      obtain ⟨i₀⟩ := hG.nonempty
      have hsum0 : ∑ i : V₁, ξ₀ i = 0 := by
        simpa [Matrix.mulVec, dotProduct, allOnesMatrix_apply] using congrFun hJ0 i₀
      have hnorm : K * ∑ i : V₁, ξ₀ i ^ 2 = 1 := by
        have h4' := h4; simp_rw [h2] at h4'; rw [hfiber_sq ξ₀] at h4'; dsimp [K]; linarith
      refine mem_qecLagrangeSpectrum_iff.mpr ⟨s • ξ₀, s * (mu / coronaOmega H lam),
        isQECLagrangeSolution_iff_mulVec.mpr ⟨?_,
          by simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum0], ?_⟩⟩
      · rw [hJ0, zero_add] at h1; ext i
        have hi := congrFun h1 i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi
        simp only [hpsi_eq, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one]
        have hdiv : coronaOmega H lam *
            ((G.distanceMatrix ℝ *ᵥ ξ₀) i - lam / coronaOmega H lam * ξ₀ i) = mu / 2 := by
          rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hom]; exact hi
        have hdiv2 : (G.distanceMatrix ℝ *ᵥ ξ₀) i - lam / coronaOmega H lam * ξ₀ i =
            mu / coronaOmega H lam / 2 := by rw [div_right_comm, eq_div_iff hom]; linarith [hdiv]
        linear_combination s * hdiv2
      · have hsq : ∑ i : V₁, (s • ξ₀) i ^ 2 = s ^ 2 * ∑ i : V₁, ξ₀ i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp; ring
        rw [hsq, Real.sq_sqrt hK_pos.le, hnorm]
    · obtain ⟨ξ', mu', hsol'⟩ := mem_qecLagrangeSpectrum_iff.mp hpsi
      obtain ⟨hmul', hsum', hsq'⟩ := isQECLagrangeSolution_iff_mulVec.mp hsol'
      let ξ₀ : V₁ → ℝ := s⁻¹ • ξ'
      have hJ0 : allOnesMatrix V₁ ℝ *ᵥ ξ₀ = 0 := funext fun j ↦ by
        simp [ξ₀, Matrix.mulVec, dotProduct, allOnesMatrix_apply, ← Finset.mul_sum, hsum']
      refine hspec.mpr ⟨ξ₀, fun x ↦ (lam * w x) • ξ₀, coronaOmega H lam * (s⁻¹ * mu'),
        (isCoronaBasicSolution_iff_isCoronaResolventSolution hdet).mpr
          (isCoronaResolventSolution_iff.mpr ⟨?_, fun _ ↦ rfl, by rw [hJ0, smul_zero], ?_⟩)⟩
      · rw [hJ0, zero_add]; ext i
        have hi := congrFun hmul' i; rw [hpsi_eq] at hi
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi
        simp only [ξ₀, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one]
        have hi' : coronaOmega H lam * (G.distanceMatrix ℝ *ᵥ ξ') i - lam * ξ' i =
            coronaOmega H lam * (mu' / 2) := by field_simp [hom] at hi; linarith
        linear_combination s⁻¹ * hi'
      · have h0_sq : ∑ i : V₁, ξ₀ i ^ 2 = K⁻¹ := by
          have hmul : ∑ i : V₁, ξ₀ i ^ 2 = s⁻¹ ^ 2 * ∑ i : V₁, ξ' i ^ 2 := by
            dsimp [ξ₀]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hmul, hsq', mul_one, inv_pow, Real.sq_sqrt hK_pos.le]
        rw [hfiber_sq ξ₀, h0_sq]
        calc
          K⁻¹ + (∑ x : V₂, (lam * w x) ^ 2) * K⁻¹ = K * K⁻¹ := by dsimp [K]; ring
          _ = 1 := mul_inv_cancel₀ hK_pos.ne'
  · exact ⟨fun h ↦ (hcond h.2).elim, fun h ↦ (hcond ⟨h.1, h.2.1⟩).elim⟩

/-- Zero-set-guarded characterization of `coronaGamma1 G H` for connected `G`. -/
theorem connected_coronaGamma1_eq_notMem_coronaOmegaZeroSet [DecidableEq V₂] {G : SimpleGraph V₁}
    (H : SimpleGraph V₂) [DecidableRel H.Adj] (hG : G.Connected) :
    coronaGamma1 G H = {lam : ℝ | -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) ∧
      lam ∉ coronaOmegaZeroSet H ∧ coronaPsi H lam ∈ G.qecLagrangeSpectrum} := by
  rw [connected_coronaGamma1_eq H hG]; ext lam
  exact and_congr_right fun hev ↦ and_congr_left fun _ ↦
    (mem_coronaOmegaZeroSet_iff_of_neg_two_sub_notMem hev).not.symm

/-- Determinant and zero-set characterization of `coronaGamma1 G H` for connected `G`. -/
theorem connected_coronaGamma1_eq_det [DecidableEq V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (hG : G.Connected) :
    coronaGamma1 G H = {lam : ℝ | (H.adjMatrix ℝ + (2 + lam) • 1).det ≠ 0 ∧
      lam ∉ coronaOmegaZeroSet H ∧ coronaPsi H lam ∈ G.qecLagrangeSpectrum} := by
  rw [connected_coronaGamma1_eq_notMem_coronaOmegaZeroSet H hG]; ext lam
  exact and_congr_left fun _ ↦ (det_adjMatrix_add_two_add_smul_ne_zero_iff H lam).symm
end DescriptionGamma1

/-! ### 4. Maximum of $\Gamma_1$ and $\Gamma_1 \cup \Gamma_2$ -/

section MaxGamma1Gamma2
/-- Every multiplier in `coronaGamma2 G H` is at most `coronaLambdaStar H` when `V₂` is nonempty. -/
theorem le_coronaLambdaStar_of_mem_coronaGamma2 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    {lam : ℝ} (hlam : lam ∈ coronaGamma2 G H) : lam ≤ coronaLambdaStar H :=
  (isGreatest_coronaOmegaZeroSet_coronaLambdaStar H).2
    ((mem_coronaOmegaZeroSet_iff_of_neg_two_sub_notMem hlam.2.1).mpr hlam.2.2)

section ConnectedNontrivial
variable {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]

private lemma le_coronaPsiInv_qec_of_mem_coronaGamma1 [DecidableEq V₂] {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected) {lam : ℝ}
    (hlam : lam ∈ coronaGamma1 G H) : lam ≤ coronaPsiInv H G.qec := by
  rw [connected_coronaGamma1_eq H hG] at hlam
  exact ((isGreatest_coronaPsi_eq_coronaPsiInv H (coronaPsi H lam)).2 rfl).trans
    ((strictMono_coronaPsiInv H).monotone (G.isGreatest_qecLagrangeSpectrum.2 hlam.2.2))

/-- If `G` is connected and `-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`, then
`coronaPsiInv H G.qec` is the greatest element of `coronaGamma1 G H`. -/
theorem connected_isGreatest_coronaGamma1 [DecidableEq V₂] {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    IsGreatest (coronaGamma1 G H) (coronaPsiInv H G.qec) := by
  refine ⟨?_, fun _ hlam ↦ le_coronaPsiInv_qec_of_mem_coronaGamma1 hG hlam⟩
  rw [connected_coronaGamma1_eq_notMem_coronaOmegaZeroSet H hG]
  exact ⟨hev, coronaPsiInv_notMem_coronaOmegaZeroSet H G.qec,
    (coronaPsi_coronaPsiInv H G.qec).symm ▸ G.isGreatest_qecLagrangeSpectrum.1⟩

/-- If `G` is connected and `-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`, then
`coronaGamma1 G H` is nonempty. -/
theorem connected_nonempty_coronaGamma1 [DecidableEq V₂] {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    (coronaGamma1 G H).Nonempty :=
  ⟨coronaPsiInv H G.qec, (connected_isGreatest_coronaGamma1 hG hev).1⟩

/-- If `G` is connected and `-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`, then
`sSup (coronaGamma1 G H) = coronaPsiInv H G.qec`. -/
theorem connected_sSup_coronaGamma1 [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    sSup (coronaGamma1 G H) = coronaPsiInv H G.qec :=
  (connected_isGreatest_coronaGamma1 hG hev).csSup_eq

/-- If `G` is connected and `-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`, then
`coronaPsiInv H G.qec` is the greatest element of `coronaGamma1 G H ∪ coronaGamma2 G H`. -/
theorem connected_isGreatest_coronaGamma1_union_coronaGamma2 [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    IsGreatest (coronaGamma1 G H ∪ coronaGamma2 G H) (coronaPsiInv H G.qec) :=
  ⟨Or.inl (connected_isGreatest_coronaGamma1 hG hev).1, fun _ h ↦ h.elim
    (le_coronaPsiInv_qec_of_mem_coronaGamma1 hG)
    (fun h2 ↦ (le_coronaLambdaStar_of_mem_coronaGamma2 h2).trans
      (coronaLambdaStar_lt_coronaPsiInv H G.qec).le)⟩

/-- If `G` is connected and `-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`, then
`sSup (coronaGamma1 G H ∪ coronaGamma2 G H) = coronaPsiInv H G.qec`. -/
theorem connected_sSup_coronaGamma1_union_coronaGamma2 [DecidableEq V₂] {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    sSup (coronaGamma1 G H ∪ coronaGamma2 G H) = coronaPsiInv H G.qec :=
  (connected_isGreatest_coronaGamma1_union_coronaGamma2 hG hev).csSup_eq

/-- Separation bound `coronaLambdaStar H < coronaPsiInv H (-1) ≤ sSup (Γ₁ ∪ Γ₂)` for connected
`G` when `-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`. -/
theorem connected_coronaPsiInv_neg_one_le_sSup_coronaGamma1_union_coronaGamma2 [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    coronaLambdaStar H < coronaPsiInv H (-1) ∧
      coronaPsiInv H (-1) ≤ sSup (coronaGamma1 G H ∪ coronaGamma2 G H) := by
  rw [connected_sSup_coronaGamma1_union_coronaGamma2 hG hev]
  exact ⟨coronaLambdaStar_lt_coronaPsiInv H (-1),
    (strictMono_coronaPsiInv H).monotone hG.neg_one_le_qec⟩
end ConnectedNontrivial
end MaxGamma1Gamma2

/-! ### 5. Provisional Formula Incorporating $\gamma_3$ -/

section ProvisionalFormula
/-- Extended-real supremum $\gamma_3 = \sup \Gamma_3 \in \mathbb{R} \cup \{-\infty, +\infty\}$ of
`coronaGamma3 G H`, taking the value `⊥ = -∞` precisely when `coronaGamma3 G H = ∅`. -/
noncomputable def coronaGamma3Sup {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) [DecidableRel H.Adj] : EReal :=
  sSup ((fun x : ℝ ↦ (x : EReal)) '' coronaGamma3 G H)

theorem coronaGamma3Sup_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    coronaGamma3Sup G H = sSup ((fun x : ℝ ↦ (x : EReal)) '' coronaGamma3 G H) := by rfl

@[simp]
theorem coronaGamma3Sup_eq_bot_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] :
    coronaGamma3Sup G H = ⊥ ↔ coronaGamma3 G H = ∅ := by
  rw [coronaGamma3Sup_def, sSup_eq_bot, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx ↦ EReal.coe_ne_bot x (h (x : EReal) ⟨x, hx, rfl⟩),
    fun h _ ⟨x, hx, _⟩ ↦ (h x hx).elim⟩

private lemma isGreatest_sSup_of_finite_nonempty {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    IsGreatest S (sSup S) := by
  have hne' := hfin.toFinset_nonempty.mpr hne
  have hmax : IsGreatest (hfin.toFinset : Set ℝ) (hfin.toFinset.max' hne') :=
    ⟨Finset.max'_mem _ hne', fun x hx ↦ Finset.le_max' _ x (by simpa using hx)⟩
  rw [Set.Finite.coe_toFinset] at hmax; rwa [← hmax.csSup_eq] at hmax

/-- Whenever `coronaGamma3 G H` is nonempty, `coronaGamma3Sup G H` coincides with the coerced real
supremum `((sSup (coronaGamma3 G H) : ℝ) : EReal)`. -/
theorem coronaGamma3Sup_of_nonempty {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    (hne : (coronaGamma3 G H).Nonempty) :
    coronaGamma3Sup G H = ((sSup (coronaGamma3 G H) : ℝ) : EReal) := by
  have hmax := isGreatest_sSup_of_finite_nonempty (finite_coronaGamma3 G H) hne
  let m : ℝ := sSup (coronaGamma3 G H)
  rw [coronaGamma3Sup_def]
  refine le_antisymm (sSup_le ?_)
    (le_sSup (s := (fun x : ℝ ↦ (x : EReal)) '' coronaGamma3 G H) ⟨m, hmax.1, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hmax.2 hx)

/-- If `G` is connected on nontrivial `V₁`, `V₂` is nonempty, and
`-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)` with `coronaGamma3 G H` nonempty, then
`(G.corona H).qec = max (coronaPsiInv H G.qec) (sSup (coronaGamma3 G H))`. -/
theorem connected_qec_corona_eq_max_sSup_coronaGamma3 {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ))
    (hne : (coronaGamma3 G H).Nonempty) :
    (G.corona H).qec = max (coronaPsiInv H G.qec) (sSup (coronaGamma3 G H)) :=
  (isGreatest_union_coronaGamma_qec_corona G H).unique
    ((connected_isGreatest_coronaGamma1_union_coronaGamma2 hG hev).union
      (isGreatest_sSup_of_finite_nonempty (finite_coronaGamma3 G H) hne))

/-- If `G` is connected on nontrivial `V₁`, `V₂` is nonempty,
`-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`, and `coronaGamma3 G H = ∅`, then
`(G.corona H).qec = coronaPsiInv H G.qec`. -/
theorem connected_qec_corona_eq_coronaPsiInv_of_coronaGamma3_eq_empty {V₁ V₂ : Type*} [Fintype V₁]
    [Nontrivial V₁] [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ))
    (hempty : coronaGamma3 G H = ∅) : (G.corona H).qec = coronaPsiInv H G.qec := by
  have hmax := isGreatest_union_coronaGamma_qec_corona G H
  rw [hempty, union_empty] at hmax
  exact hmax.unique (connected_isGreatest_coronaGamma1_union_coronaGamma2 hG hev)

/-- Extended-real provisional formula for `(G.corona H).qec`: for connected `G` on nontrivial `V₁`,
nonempty `V₂`, and `-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`,
`((G.corona H).qec : EReal) = max (coronaPsiInv H G.qec : EReal) (coronaGamma3Sup G H)`. -/
theorem connected_coe_qec_corona_eq_max_coronaGamma3Sup {V₁ V₂ : Type*} [Fintype V₁]
    [Nontrivial V₁] [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)) :
    ((G.corona H).qec : EReal) = max (coronaPsiInv H G.qec : EReal) (coronaGamma3Sup G H) := by
  rcases (coronaGamma3 G H).eq_empty_or_nonempty with hempty | hne
  · rw [connected_qec_corona_eq_coronaPsiInv_of_coronaGamma3_eq_empty hG hev hempty,
      coronaGamma3Sup_eq_bot_iff.mpr hempty, max_bot_right]
  · rw [connected_qec_corona_eq_max_sSup_coronaGamma3 hG hev hne,
      coronaGamma3Sup_of_nonempty hne]
    exact EReal.coe_strictMono.monotone.map_max

/-- Every element of `coronaGamma3 G H` is at most
`-sInf (spectrum ℝ (H.adjMatrix ℝ)) - 2` when `V₂` is nonempty. -/
theorem le_neg_sInf_sub_two_of_mem_coronaGamma3 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    {lam : ℝ} (hlam : lam ∈ coronaGamma3 G H) :
    lam ≤ -sInf (spectrum ℝ (H.adjMatrix ℝ)) - 2 := by
  linarith [(isLeast_sInf_spectrum_adjMatrix H).2 hlam.2]

/-- Extended-real upper bound
`coronaGamma3Sup G H ≤ (-sInf (spectrum ℝ (H.adjMatrix ℝ)) - 2 : EReal)` for nonempty `V₂`. -/
theorem coronaGamma3Sup_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
    [DecidableEq V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    coronaGamma3Sup G H ≤ ((-sInf (spectrum ℝ (H.adjMatrix ℝ)) - 2 : ℝ) : EReal) := by
  rw [coronaGamma3Sup_def]; refine sSup_le ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (le_neg_sInf_sub_two_of_mem_coronaGamma3 hlam)

/-- Real supremum upper bound
`sSup (coronaGamma3 G H) ≤ -sInf (spectrum ℝ (H.adjMatrix ℝ)) - 2` when `V₂` and
`coronaGamma3 G H` are nonempty. -/
theorem sSup_coronaGamma3_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₂]
    [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    (hne : (coronaGamma3 G H).Nonempty) :
    sSup (coronaGamma3 G H) ≤ -sInf (spectrum ℝ (H.adjMatrix ℝ)) - 2 :=
  csSup_le hne fun _ hlam ↦ le_neg_sInf_sub_two_of_mem_coronaGamma3 hlam
end ProvisionalFormula

/-! ### 6. Main Formulas for $\mathrm{QEC}(G \odot H)$ -/

section MainFormulas
variable {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]

/-- Threshold criterion for `(G.corona H).qec = coronaPsiInv H G.qec`: if `G` is connected,
`-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`, and there exists `q₀ ≤ (G.corona H).qec`
with `coronaGamma3 G H ∩ Set.Ici q₀ = ∅`, then `(G.corona H).qec = coronaPsiInv H G.qec`. -/
theorem connected_qec_corona_eq_coronaPsiInv_of_inter_Ici_eq_empty [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ))
    (hq : ∃ q₀ : ℝ, q₀ ≤ (G.corona H).qec ∧ coronaGamma3 G H ∩ Set.Ici q₀ = ∅) :
    (G.corona H).qec = coronaPsiInv H G.qec := by
  obtain ⟨q₀, hq₀, hinter⟩ := hq
  have h12 := connected_isGreatest_coronaGamma1_union_coronaGamma2 hG hev
  have hnot3 : (G.corona H).qec ∉ coronaGamma3 G H := fun h3 ↦
    Set.eq_empty_iff_forall_notMem.mp hinter (G.corona H).qec ⟨h3, hq₀⟩
  exact le_antisymm (h12.2 ((isGreatest_union_coronaGamma_qec_corona G H).1.resolve_right hnot3))
    ((isGreatest_union_coronaGamma_qec_corona G H).2 (Or.inl h12.1))

private lemma coronaPsiInv_zero_eq_zero_of_neg_two_le_sInf [DecidableEq V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] (hmin : -2 ≤ sInf (spectrum ℝ (H.adjMatrix ℝ))) :
    coronaPsiInv H 0 = 0 := by
  have hleast : IsLeast (H.mainEigenvalues ∪ {-2}) (-2) :=
    ⟨Or.inr rfl, fun x hx ↦ hx.elim
      (fun hm ↦ hmin.trans ((isLeast_sInf_spectrum_adjMatrix H).2
        (mainEigenvalues_subset_spectrum_adjMatrix H hm)))
      (fun hEq ↦ (Set.mem_singleton_iff.mp hEq).ge)⟩
  rw [coronaPsiInv_zero H, hleast.csInf_eq]; ring

/-- Main formula for `(G.corona H).qec` when `G` is connected,
`-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`,
`-2 ≤ sInf (spectrum ℝ (H.adjMatrix ℝ))`, and `0 ≤ G.qec`. -/
theorem connected_qec_corona_eq_coronaPsiInv_of_neg_two_le_sInf_of_nonneg [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ))
    (hmin : -2 ≤ sInf (spectrum ℝ (H.adjMatrix ℝ))) (hqec : 0 ≤ G.qec) :
    (G.corona H).qec = coronaPsiInv H G.qec := by
  have hpsi_nonneg : 0 ≤ coronaPsiInv H G.qec := by
    rw [← coronaPsiInv_zero_eq_zero_of_neg_two_le_sInf hmin]
    exact (strictMono_coronaPsiInv H).monotone hqec
  have hsup : coronaGamma3Sup G H ≤ (coronaPsiInv H G.qec : EReal) :=
    (coronaGamma3Sup_le G H).trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have hmax := connected_coe_qec_corona_eq_max_coronaGamma3Sup hG hev
  rw [max_eq_left hsup] at hmax; exact EReal.coe_injective hmax

/-- Main formula for `(G.corona H).qec` when `sInf (spectrum ℝ (H.adjMatrix ℝ)) > -√2` (without
sign restrictions on `G.qec`): if `G` is connected,
`-2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ)`, and
`-Real.sqrt 2 < sInf (spectrum ℝ (H.adjMatrix ℝ))`, then
`(G.corona H).qec = coronaPsiInv H G.qec`. -/
theorem connected_qec_corona_eq_coronaPsiInv_of_neg_sqrt_two_lt_sInf [DecidableEq V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ))
    (hmin : -Real.sqrt 2 < sInf (spectrum ℝ (H.adjMatrix ℝ))) :
    (G.corona H).qec = coronaPsiInv H G.qec := by
  refine connected_qec_corona_eq_coronaPsiInv_of_inter_Ici_eq_empty hG hev
    ⟨-2 + Real.sqrt 2, connected_neg_two_add_sqrt_two_le_qec_corona H hG, ?_⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun lam ⟨h3, hge⟩ ↦ ?_
  have hle := le_neg_sInf_sub_two_of_mem_coronaGamma3 h3
  have hge' : -2 + Real.sqrt 2 ≤ lam := hge; linarith

/-- Main formula for `(G.corona H).qec` when
`-2 - coronaPsiInv H G.qec < sInf (spectrum ℝ (H.adjMatrix ℝ))` for connected `G`. -/
theorem connected_qec_corona_eq_coronaPsiInv_of_lt_sInf [DecidableEq V₂] {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [DecidableRel H.Adj] (hG : G.Connected)
    (hlt : -2 - coronaPsiInv H G.qec < sInf (spectrum ℝ (H.adjMatrix ℝ))) :
    (G.corona H).qec = coronaPsiInv H G.qec := by
  have hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ) := fun hm ↦
    not_le_of_gt hlt ((isLeast_sInf_spectrum_adjMatrix H).2 hm)
  have hsup : coronaGamma3Sup G H ≤ (coronaPsiInv H G.qec : EReal) :=
    (coronaGamma3Sup_le G H).trans (EReal.coe_le_coe_iff.mpr (by linarith))
  have hmax := connected_coe_qec_corona_eq_max_coronaGamma3Sup hG hev
  rw [max_eq_left hsup] at hmax; exact EReal.coe_injective hmax
end MainFormulas

/-! ### 7. Cluster Graphs, Induced $P_3$-Freeness, and $\min \mathrm{ev}(A_H) > -\sqrt{2}$ -/

section InducedPathThree
/-- Rayleigh lower bound for `sInf (spectrum ℝ (H.adjMatrix ℝ))` on a nonempty finite vertex
type. -/
theorem sInf_spectrum_adjMatrix_mul_sum_sq_le_dotProduct {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] (v : V₂ → ℝ) :
    sInf (spectrum ℝ (H.adjMatrix ℝ)) * ∑ x : V₂, v x ^ 2 ≤
      dotProduct v (H.adjMatrix ℝ *ᵥ v) := by
  let A := H.adjMatrix ℝ
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (H.isSymm_adjMatrix (α := ℝ))
  let S := A.charpoly.roots.toFinset
  have hproj_nn (α : ℝ) : 0 ≤ dotProduct v (A.realSpectralProj α *ᵥ v) := by
    have hsq : dotProduct (A.realSpectralProj α *ᵥ v) (A.realSpectralProj α *ᵥ v) =
        dotProduct v (A.realSpectralProj α *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A.realSpectralProj_transpose,
        Matrix.mulVec_mulVec, A.realSpectralProj_mul_self, dotProduct_comm]
    rw [← hsq]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hsum_one : ∑ α ∈ S, dotProduct v (A.realSpectralProj α *ᵥ v) = ∑ x : V₂, v x ^ 2 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, Matrix.sum_realSpectralProj_eq_one hH,
      Matrix.one_mulVec]
    simp [dotProduct, sq]
  have hsum_A : ∑ α ∈ S, α * dotProduct v (A.realSpectralProj α *ᵥ v) = dotProduct v (A *ᵥ v) := by
    conv_rhs => rw [← Matrix.sum_smul_realSpectralProj_eq hH]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← hsum_one, Finset.mul_sum, ← hsum_A]
  refine Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_right
    ((isLeast_sInf_spectrum_adjMatrix H).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hα))))
    (hproj_nn α)

private lemma le_sInf_spectrum_adjMatrix_iff {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] {c : ℝ} :
    c ≤ sInf (spectrum ℝ (H.adjMatrix ℝ)) ↔
      ∀ v : V₂ → ℝ, c * ∑ x : V₂, v x ^ 2 ≤ dotProduct v (H.adjMatrix ℝ *ᵥ v) := by
  refine ⟨fun hc v ↦ (mul_le_mul_of_nonneg_right hc
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (sInf_spectrum_adjMatrix_mul_sum_sq_le_dotProduct H v), fun h ↦ ?_⟩
  have hm := (isLeast_sInf_spectrum_adjMatrix H).1
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hm
  obtain ⟨v, hv0, heig⟩ := hm
  have hv_pos : 0 < ∑ x : V₂, v x ^ 2 := by
    by_contra hle; push Not at hle
    exact hv0 <| funext fun x ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg (v y)).mp
        (le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) x (Finset.mem_univ x))
  have hdot : dotProduct v (H.adjMatrix ℝ *ᵥ v) =
      sInf (spectrum ℝ (H.adjMatrix ℝ)) * ∑ x : V₂, v x ^ 2 := by
    rw [heig, dotProduct_smul, smul_eq_mul]; simp [dotProduct, sq]
  exact le_of_mul_le_mul_right ((h v).trans_eq hdot) hv_pos

private lemma sInf_spectrum_adjMatrix_le_of_embedding {W V₂ : Type*} [Fintype W] [Nonempty W]
    [DecidableEq W] [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] {G' : SimpleGraph W}
    [DecidableRel G'.Adj] {H : SimpleGraph V₂} [DecidableRel H.Adj] (e : G' ↪g H) :
    sInf (spectrum ℝ (H.adjMatrix ℝ)) ≤ sInf (spectrum ℝ (G'.adjMatrix ℝ)) := by
  refine (le_sInf_spectrum_adjMatrix_iff G').mpr fun u ↦ ?_
  let v : V₂ → ℝ := fun x ↦ ∑ i : W, if x = e i then u i else 0
  have hv_apply (i : W) : v (e i) = u i := by simp [v, e.injective.eq_iff]
  have hv_sum (f : V₂ → ℝ) : ∑ x : V₂, v x * f x = ∑ i : W, u i * f (e i) := by
    dsimp [v]; simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hsq : ∑ x : V₂, v x ^ 2 = ∑ i : W, u i ^ 2 := by
    simp_rw [sq]; rw [hv_sum v]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hv_apply i]
  have hquad : dotProduct v (H.adjMatrix ℝ *ᵥ v) = dotProduct u (G'.adjMatrix ℝ *ᵥ u) := by
    rw [dotProduct, hv_sum (H.adjMatrix ℝ *ᵥ v), dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (u i * ·) ?_
    rw [Matrix.mulVec, dotProduct, show (∑ y : V₂, H.adjMatrix ℝ (e i) y * v y) =
        ∑ y : V₂, v y * H.adjMatrix ℝ (e i) y from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      hv_sum (fun y ↦ H.adjMatrix ℝ (e i) y), Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_comm, adjMatrix_apply, adjMatrix_apply]
      by_cases hadj : G'.Adj i j
      · simp [hadj, e.map_rel_iff.mpr hadj]
      · simp [hadj, mt e.map_rel_iff.mp hadj]
  rw [← hsq, ← hquad]; exact sInf_spectrum_adjMatrix_mul_sum_sq_le_dotProduct H v

/-- The smallest adjacency eigenvalue of `pathGraph 3` is `-Real.sqrt 2`. -/
theorem sInf_spectrum_adjMatrix_pathGraph_three :
    sInf (spectrum ℝ ((pathGraph 3).adjMatrix ℝ)) = -Real.sqrt 2 := by
  set r : ℝ := Real.sqrt 2
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg 2
  refine le_antisymm ?_ ((le_sInf_spectrum_adjMatrix_iff (pathGraph 3)).mpr fun v ↦ ?_)
  · let u : Fin 3 → ℝ := ![1, -r, 1]
    have heig : (pathGraph 3).adjMatrix ℝ *ᵥ u = (-r) • u := by
      ext i; fin_cases i
      · simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj]
      · simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply,
          pathGraph_adj, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one,
          Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; linarith [hr2]
      · simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj]
    refine (isLeast_sInf_spectrum_adjMatrix (pathGraph 3)).2 ?_
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨u, fun h ↦ one_ne_zero (congrFun h 0), heig⟩
  · have hdiff : dotProduct v ((pathGraph 3).adjMatrix ℝ *ᵥ v) - (-r) * ∑ i : Fin 3, v i ^ 2 =
        r * ((v 0 + (r / 2) * v 1) ^ 2 + (v 2 + (r / 2) * v 1) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, adjMatrix_apply, pathGraph_adj,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num; linear_combination -(v 0 * v 1 + v 1 * v 2 + (r / 2) * v 1 ^ 2) * hr2
    have hnn : 0 ≤ r * ((v 0 + (r / 2) * v 1) ^ 2 + (v 2 + (r / 2) * v 1) ^ 2) := by positivity
    linarith

/-- A simple graph `H` contains no induced `pathGraph 3` iff reflexive adjacency
`fun x y ↦ x = y ∨ H.Adj x y` is an equivalence relation (disjoint union of complete graphs). -/
theorem isEmpty_pathGraph_three_embedding_iff_equivalence {V₂ : Type*} (H : SimpleGraph V₂) :
    IsEmpty (pathGraph 3 ↪g H) ↔ Equivalence (fun x y : V₂ ↦ x = y ∨ H.Adj x y) := by
  refine ⟨fun hEmpty ↦ ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm), ?_⟩, fun heq ↦ ⟨fun e ↦ ?_⟩⟩
  · intro x y z hxy hyz
    rcases hxy with rfl | hxy; · exact hyz
    rcases hyz with rfl | hyz; · exact Or.inr hxy
    by_cases hxz_eq : x = z; · exact Or.inl hxz_eq
    by_cases hxz : H.Adj x z; · exact Or.inr hxz
    exfalso
    have hxy_ne : x ≠ y := H.ne_of_adj hxy; have hyz_ne : y ≠ z := H.ne_of_adj hyz
    let f : Fin 3 → V₂ := ![x, y, z]
    have hfinj : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      exacts [rfl, (hxy_ne hij).elim, (hxz_eq hij).elim, (hxy_ne hij.symm).elim, rfl,
        (hyz_ne hij).elim, (hxz_eq hij.symm).elim, (hyz_ne hij.symm).elim, rfl]
    refine hEmpty.false ⟨⟨f, hfinj⟩, fun {i j} ↦ ?_⟩
    fin_cases i <;> fin_cases j
    exacts [iff_of_false (H.loopless.irrefl x) (by decide), iff_of_true hxy (by decide),
      iff_of_false hxz (by decide), iff_of_true hxy.symm (by decide),
      iff_of_false (H.loopless.irrefl y) (by decide), iff_of_true hyz (by decide),
      iff_of_false (fun h ↦ hxz h.symm) (by decide), iff_of_true hyz.symm (by decide),
      iff_of_false (H.loopless.irrefl z) (by decide)]
  · have h01 : H.Adj (e 0) (e 1) := e.map_rel_iff.mpr (by decide)
    have h12 : H.Adj (e 1) (e 2) := e.map_rel_iff.mpr (by decide)
    rcases heq.trans (Or.inr h01) (Or.inr h12) with h02_eq | h02_adj
    · exact absurd (e.injective h02_eq) (by decide)
    · exact absurd (e.map_rel_iff.mp h02_adj) (by decide)

private lemma neg_one_le_sInf_spectrum_adjMatrix_of_equivalence {V₂ : Type*} [Fintype V₂]
    [Nonempty V₂] [DecidableEq V₂] {H : SimpleGraph V₂} [DecidableRel H.Adj]
    (heq : Equivalence (fun x y : V₂ ↦ x = y ∨ H.Adj x y)) :
    -1 ≤ sInf (spectrum ℝ (H.adjMatrix ℝ)) := by
  refine (le_sInf_spectrum_adjMatrix_iff H).mpr fun v ↦ ?_
  classical
  let s : Setoid V₂ := ⟨fun x y ↦ x = y ∨ H.Adj x y, heq⟩
  let q : V₂ → Quotient s := Quotient.mk s
  let A : Matrix V₂ V₂ ℝ := H.adjMatrix ℝ
  have hclass : ∑ c : Quotient s, (∑ x : V₂, if q x = c then v x else 0) ^ 2 =
      (∑ x : V₂, v x ^ 2) + dotProduct v (A *ᵥ v) := by
    have hlhs : ∑ c : Quotient s, (∑ x : V₂, if q x = c then v x else 0) ^ 2 =
        ∑ x : V₂, ∑ y : V₂, if q x = q y then v x * v y else 0 := by
      simp_rw [sq, Finset.sum_mul]; conv_lhs => arg 2; ext c; arg 2; ext x; rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hc : ∑ c : Quotient s, (if q x = c then v x else 0) * (if q y = c then v y else 0) =
          ∑ c : Quotient s, if c = q x then (if q y = c then v x * v y else 0) else 0 :=
        Finset.sum_congr rfl fun c _ ↦ by
          by_cases hx : c = q x
          · subst hx; simp
          · simp [hx, Ne.symm hx]
      rw [hc, Finset.sum_ite_eq' Finset.univ (q x)]
      simp only [Finset.mem_univ, ↓reduceIte]
      by_cases hq : q x = q y
      · simp [hq]
      · simp [hq, Ne.symm hq]
    rw [hlhs, dotProduct, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, sq, show v x * v x +
        ∑ y : V₂, v x * (A x y * v y) =
        ∑ y : V₂, ((if y = x then v x * v x else 0) + v x * (A x y * v y)) by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x]; simp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hqxy : (q x = q y) ↔ (x = y ∨ H.Adj x y) := Quotient.eq
    rw [show A x y = if H.Adj x y then 1 else 0 from adjMatrix_apply ..]
    by_cases hxy : x = y
    · subst hxy
      simp
    · by_cases hadj : H.Adj x y
      · have hqy : q x = q y := hqxy.mpr (Or.inr hadj)
        simp [hqy, Ne.symm hxy, hadj]
      · have hqn : q x ≠ q y := mt hqxy.mp (not_or.mpr ⟨hxy, hadj⟩)
        simp [hqn, Ne.symm hxy, hadj]
  have hnn : 0 ≤ ∑ c : Quotient s, (∑ x : V₂, if q x = c then v x else 0) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  dsimp [A] at hclass; linarith

/-- On a nonempty finite vertex type, `-Real.sqrt 2 < sInf (spectrum ℝ (H.adjMatrix ℝ))` holds if
and only if `H` contains no induced `pathGraph 3` (`IsEmpty (pathGraph 3 ↪g H)`). -/
theorem neg_sqrt_two_lt_sInf_spectrum_adjMatrix_iff_isEmpty_pathGraph_three_embedding
    {V₂ : Type*} [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] :
    -Real.sqrt 2 < sInf (spectrum ℝ (H.adjMatrix ℝ)) ↔ IsEmpty (pathGraph 3 ↪g H) := by
  refine ⟨fun hlt ↦ ⟨fun e ↦ ?_⟩, fun hEmpty ↦ ?_⟩
  · have hle := sInf_spectrum_adjMatrix_le_of_embedding e
    rw [sInf_spectrum_adjMatrix_pathGraph_three] at hle; linarith
  · have h1 := neg_one_le_sInf_spectrum_adjMatrix_of_equivalence
      ((isEmpty_pathGraph_three_embedding_iff_equivalence H).mp hEmpty)
    have hsqrt : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith

/-- On a nonempty finite vertex type, `-Real.sqrt 2 < sInf (spectrum ℝ (H.adjMatrix ℝ))` holds if
and only if `H` is a disjoint union of complete graphs
(`Equivalence (fun x y ↦ x = y ∨ H.Adj x y)`). -/
theorem neg_sqrt_two_lt_sInf_spectrum_adjMatrix_iff_equivalence {V₂ : Type*} [Fintype V₂]
    [Nonempty V₂] [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    -Real.sqrt 2 < sInf (spectrum ℝ (H.adjMatrix ℝ)) ↔
      Equivalence (fun x y : V₂ ↦ x = y ∨ H.Adj x y) :=
  (neg_sqrt_two_lt_sInf_spectrum_adjMatrix_iff_isEmpty_pathGraph_three_embedding H).trans
    (isEmpty_pathGraph_three_embedding_iff_equivalence H)

/-- If a finite simple graph `H` on a nonempty vertex type contains no induced `pathGraph 3`, then
`sInf (spectrum ℝ (H.adjMatrix ℝ)) = 0` or `sInf (spectrum ℝ (H.adjMatrix ℝ)) = -1`. -/
theorem sInf_spectrum_adjMatrix_eq_zero_or_neg_one_of_isEmpty_pathGraph_three_embedding
    {V₂ : Type*} [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] {H : SimpleGraph V₂}
    [DecidableRel H.Adj] (hEmpty : IsEmpty (pathGraph 3 ↪g H)) :
    sInf (spectrum ℝ (H.adjMatrix ℝ)) = 0 ∨ sInf (spectrum ℝ (H.adjMatrix ℝ)) = -1 := by
  have hge := neg_one_le_sInf_spectrum_adjMatrix_of_equivalence
    ((isEmpty_pathGraph_three_embedding_iff_equivalence H).mp hEmpty)
  by_cases hadj_ex : ∃ x y : V₂, H.Adj x y
  · right
    obtain ⟨x, y, hadj⟩ := hadj_ex; have hxy : x ≠ y := H.ne_of_adj hadj
    let e : pathGraph 2 ↪g H :=
      ⟨⟨![x, y], fun i j hij ↦ by
          fin_cases i <;> fin_cases j
          exacts [rfl, (hxy hij).elim, (hxy hij.symm).elim, rfl]⟩,
        fun {i j} ↦ by
          fin_cases i <;> fin_cases j
          exacts [iff_of_false (H.loopless.irrefl x) (by decide), iff_of_true hadj (by decide),
            iff_of_true hadj.symm (by decide), iff_of_false (H.loopless.irrefl y) (by decide)]⟩
    have hle := sInf_spectrum_adjMatrix_le_of_embedding e
    have hp2 : sInf (spectrum ℝ ((pathGraph 2).adjMatrix ℝ)) ≤ -1 := by
      let u : Fin 2 → ℝ := ![1, -1]
      have heig : (pathGraph 2).adjMatrix ℝ *ᵥ u = (-1 : ℝ) • u := by
        ext i; fin_cases i <;>
          simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, adjMatrix_apply, pathGraph_adj]
      refine (isLeast_sInf_spectrum_adjMatrix (pathGraph 2)).2 ?_
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      exact ⟨u, fun h ↦ one_ne_zero (congrFun h 0), heig⟩
    linarith
  · left
    push Not at hadj_ex; obtain ⟨x₀⟩ := ‹Nonempty V₂›
    have hA0 : H.adjMatrix ℝ = 0 := by ext x y; simp [adjMatrix_apply, hadj_ex x y]
    have hev0 : spectrum ℝ (H.adjMatrix ℝ) = {0} := by
      rw [hA0]
      ext α; rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, Set.mem_singleton_iff]
      refine ⟨fun ⟨v, hv0, hv⟩ ↦ ?_, fun hα ↦ ?_⟩
      · rw [Matrix.zero_mulVec] at hv; by_contra hne
        exact hv0 ((smul_eq_zero.mp hv.symm).resolve_left hne)
      · subst hα
        exact ⟨1, fun h ↦ one_ne_zero (congrFun h x₀), by rw [Matrix.zero_mulVec, zero_smul]⟩
    rw [hev0, csInf_singleton]

private lemma adjMatrix_mulVec_add_self {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (H : SimpleGraph V₂) [DecidableRel H.Adj] (v : V₂ → ℝ) (x : V₂) :
    (H.adjMatrix ℝ *ᵥ v) x + v x = ∑ y : V₂, if x = y ∨ H.Adj x y then v y else 0 := by
  rw [Matrix.mulVec, dotProduct, show v x = ∑ y : V₂, if y = x then v y else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [adjMatrix_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : H.Adj x y
    · simp [hxy, Ne.symm hxy, hadj]
    · simp [hxy, Ne.symm hxy, hadj]

private lemma neg_one_notMem_mainEigenvalues_of_equivalence {V₂ : Type*} [Fintype V₂]
    {H : SimpleGraph V₂} [DecidableRel H.Adj]
    (heq : Equivalence (fun x y : V₂ ↦ x = y ∨ H.Adj x y)) :
    (-1 : ℝ) ∉ H.mainEigenvalues := by
  let _ := Classical.decEq V₂
  rw [H.mem_mainEigenvalues_iff, H.isMainEigenvalue_iff]
  rintro ⟨v, hv, hsum⟩
  classical
  let s : Setoid V₂ := ⟨fun x y ↦ x = y ∨ H.Adj x y, heq⟩
  let q : V₂ → Quotient s := Quotient.mk s
  have hclass : ∀ c : Quotient s, ∑ y : V₂, (if q y = c then v y else 0) = 0 := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      have h0 : (H.adjMatrix ℝ *ᵥ v) x + v x = 0 := by
        rw [hv, Pi.smul_apply, smul_eq_mul]; ring
      rw [adjMatrix_mulVec_add_self] at h0
      refine Eq.trans (Finset.sum_congr rfl fun y _ ↦ ?_) h0
      have hqxy : (q y = ⟦x⟧) ↔ (x = y ∨ H.Adj x y) := by
        change Quotient.mk s y = Quotient.mk s x ↔ _
        rw [Quotient.eq]; exact ⟨fun h ↦ heq.symm h, fun h ↦ heq.symm h⟩
      by_cases h : x = y ∨ H.Adj x y
      · simp [hqxy.mpr h, h]
      · simp [hqxy, h]
  apply hsum
  calc
    ∑ y : V₂, v y = ∑ y : V₂, ∑ c : Quotient s, (if q y = c then v y else 0) :=
      Finset.sum_congr rfl fun y _ ↦ by simp
    _ = ∑ c : Quotient s, ∑ y : V₂, (if q y = c then v y else 0) := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun c _ ↦ hclass c

private lemma coronaOmega_neg_one_nonpos_of_equivalence {V₂ : Type*} [Fintype V₂] [Nonempty V₂]
    {H : SimpleGraph V₂} (heq : Equivalence (fun x y : V₂ ↦ x = y ∨ H.Adj x y)) :
    coronaOmega H (-1) ≤ 0 := by
  classical
  let A : Matrix V₂ V₂ ℝ := H.adjMatrix ℝ
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (H.isSymm_adjMatrix (α := ℝ))
  have hge : -1 ≤ sInf (spectrum ℝ A) := neg_one_le_sInf_spectrum_adjMatrix_of_equivalence heq
  have hnot_neg2 : (-2 : ℝ) ∉ matrixMainEigenvalues A := fun hm ↦ by
    have hle := (isLeast_sInf_spectrum_adjMatrix H).2 (matrixMainEigenvalues_subset_spectrum A hm)
    linarith
  have hnot_neg1 : (-1 : ℝ) ∉ matrixMainEigenvalues A := by
    rw [matrixMainEigenvalues_adjMatrix H]
    exact neg_one_notMem_mainEigenvalues_of_equivalence heq
  let S (x : V₂) : Finset V₂ := Finset.univ.filter fun y ↦ x = y ∨ H.Adj x y
  have hS_eq : ∀ {x y : V₂}, (x = y ∨ H.Adj x y) → S x = S y := fun hxy ↦ by
    ext z; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxz ↦ heq.trans (heq.symm hxy) hxz, fun hyz ↦ heq.trans hxy hyz⟩
  let f : V₂ → ℝ := fun x ↦ ((S x).card : ℝ)⁻¹
  have hAf : (A + 1) *ᵥ f = 1 := funext fun x ↦ by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.one_apply,
      adjMatrix_mulVec_add_self]
    have hsum : ∑ y : V₂, (if x = y ∨ H.Adj x y then f y else 0) =
        ∑ _y ∈ S x, ((S x).card : ℝ)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      dsimp [f]; rw [hS_eq hy]
    have hpos : (S x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Or.inl rfl⟩⟩
    rw [hsum, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.card_pos.ne')]
  have hdot_f : 1 ≤ dotProduct (1 : V₂ → ℝ) f := by
    obtain ⟨x₀⟩ := ‹Nonempty V₂›
    have hsub : S x₀ ⊆ Finset.univ := Finset.subset_univ _
    have hsum_x0 : ∑ x ∈ S x₀, f x = 1 := by
      have hconst : ∑ x ∈ S x₀, f x = ∑ _x ∈ S x₀, ((S x₀).card : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          dsimp [f]; rw [hS_eq hx]
      have hpos : (S x₀).Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, Or.inl rfl⟩⟩
      rw [hconst, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.card_pos.ne')]
    rw [dotProduct]
    calc
      (1 : ℝ) = ∑ x ∈ S x₀, f x := hsum_x0.symm
      _ ≤ ∑ x : V₂, f x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ by
        dsimp [f]; positivity
      _ = ∑ x : V₂, 1 * f x := Finset.sum_congr rfl fun _ _ ↦ (one_mul _).symm
  have hproj_f (α : ℝ) : A.realSpectralProj α *ᵥ 1 = (α + 1) • (A.realSpectralProj α *ᵥ f) := by
    calc
      A.realSpectralProj α *ᵥ 1 = A.realSpectralProj α *ᵥ ((A + 1) *ᵥ f) := by rw [hAf]
      _ = (A.realSpectralProj α * (A + 1)) *ᵥ f := by rw [Matrix.mulVec_mulVec]
      _ = (α • A.realSpectralProj α + A.realSpectralProj α) *ᵥ f := by
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.realSpectralProj_mul hH α]
      _ = (α + 1) • (A.realSpectralProj α *ᵥ f) := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, add_smul, one_smul]
  have hterm_roots (α : ℝ) :
      (if α ∈ matrixMainEigenvalues A then (α + 1)⁻¹ * projAllOnesSq A α else 0) =
        dotProduct 1 (A.realSpectralProj α *ᵥ f) := by
    split_ifs with hα
    · have hne : α + 1 ≠ 0 := fun h0 ↦ hnot_neg1 (by convert hα using 1; linarith)
      rw [projAllOnesSq_eq_dotProduct_one, hproj_f, dotProduct_smul, smul_eq_mul,
        inv_mul_cancel_left₀ hne]
    · have h0 : A.realSpectralProj α *ᵥ 1 = 0 := not_not.mp
        (mt (mem_matrixMainEigenvalues_iff_realSpectralProj_mulVec_one_ne_zero A α).mpr hα)
      have hdot0 : dotProduct 1 (A.realSpectralProj α *ᵥ f) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A.realSpectralProj_transpose, h0,
          zero_dotProduct]
      exact hdot0.symm
  have hroots_sub : (finite_matrixMainEigenvalues A).toFinset ⊆ A.charpoly.roots.toFinset := by
    intro α hα
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp
        (matrixMainEigenvalues_subset_spectrum A ((Set.Finite.mem_toFinset _).mp hα))))
  have hother_eq : matrixMainOtherFinset A = (finite_matrixMainEigenvalues A).toFinset := by
    ext α; simp only [mem_matrixMainOtherFinset_iff, Set.Finite.mem_toFinset, and_iff_left_iff_imp]
    rintro hα rfl; exact hnot_neg2 hα
  have hsum_inv : ∑ α ∈ matrixMainOtherFinset A, (α + 1)⁻¹ * projAllOnesSq A α =
      dotProduct (1 : V₂ → ℝ) f := by
    rw [hother_eq]
    calc
      ∑ α ∈ (finite_matrixMainEigenvalues A).toFinset, (α + 1)⁻¹ * projAllOnesSq A α
          = ∑ α ∈ A.charpoly.roots.toFinset,
              if α ∈ matrixMainEigenvalues A then (α + 1)⁻¹ * projAllOnesSq A α else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by
              ext α; simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
              exact ⟨fun h ↦ ⟨hroots_sub ((Set.Finite.mem_toFinset _).mpr h), h⟩, And.right⟩)
              fun _ _ ↦ rfl
      _ = ∑ α ∈ A.charpoly.roots.toFinset, dotProduct 1 (A.realSpectralProj α *ᵥ f) :=
            Finset.sum_congr rfl fun α _ ↦ hterm_roots α
      _ = dotProduct 1 ((∑ α ∈ A.charpoly.roots.toFinset, A.realSpectralProj α) *ᵥ f) := by
            rw [Matrix.sum_mulVec, dotProduct_sum]
      _ = dotProduct 1 f := by rw [Matrix.sum_realSpectralProj_eq_one hH, Matrix.one_mulVec]
  rw [← coronaOmega_adjMatrix H, matrixCoronaOmega_def,
    (projAllOnesSq_eq_zero_iff A (-2)).mpr hnot_neg2, add_zero]
  have hsum_neg : ∑ α ∈ matrixMainOtherFinset A, (-1 / (α + 2 + (-1))) * projAllOnesSq A α =
      -(∑ α ∈ matrixMainOtherFinset A, (α + 1)⁻¹ * projAllOnesSq A α) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ by
      rw [show α + 2 + (-1 : ℝ) = α + 1 by ring, neg_div, one_div, neg_mul]
  rw [hsum_neg, hsum_inv]
  linarith

private lemma neg_one_le_coronaLambdaStar_of_isEmpty_pathGraph_three_embedding {V₂ : Type*}
    [Fintype V₂] [Nonempty V₂] {H : SimpleGraph V₂}
    (hEmpty : IsEmpty (pathGraph 3 ↪g H)) :
    -1 ≤ coronaLambdaStar H := by
  classical
  have heq := (isEmpty_pathGraph_three_embedding_iff_equivalence H).mp hEmpty
  have hge := neg_one_le_sInf_spectrum_adjMatrix_of_equivalence heq
  have hnot_neg1 := neg_one_notMem_mainEigenvalues_of_equivalence heq
  have hpoles : Set.Icc (-1 : ℝ) 0 ⊆ (coronaOmegaPoles H)ᶜ := by
    intro lam hlam hp
    rw [mem_coronaOmegaPoles_iff] at hp
    have hle := (isLeast_sInf_spectrum_adjMatrix H).2
      (mainEigenvalues_subset_spectrum_adjMatrix H hp.1)
    have hlt : -1 ≤ lam := hlam.1
    have hne : -lam - 2 ≠ -1 := fun h0 ↦ hnot_neg1 (h0 ▸ hp.1)
    exact hne (by linarith)
  have hcont : ContinuousOn (coronaOmega H) (Set.Icc (-1) 0) := fun lam hlam ↦
    (analyticAt_coronaOmega H (hpoles hlam)).continuousAt.continuousWithinAt
  have hneg1 : coronaOmega H (-1) ≤ 0 := coronaOmega_neg_one_nonpos_of_equivalence heq
  have h0 : (0 : ℝ) < coronaOmega H 0 := by
    rw [← coronaOmega_adjMatrix H, matrixCoronaOmega_zero]
    linarith [projAllOnesSq_nonneg (H.adjMatrix ℝ) (-2)]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont ⟨hneg1, h0.le⟩
  have hz_mem : z ∈ coronaOmegaZeroSet H := (mem_coronaOmegaZeroSet_iff H z).mpr ⟨hpoles hz, hz0⟩
  exact hz.1.trans ((isGreatest_coronaOmegaZeroSet_coronaLambdaStar H).2 hz_mem)

/-- Remark 4.12 corollary: if `G` is connected on nontrivial `V₁`, `V₂` is nonempty, and `H`
contains no induced `pathGraph 3` (i.e. `H` is a disjoint union of complete graphs), then
`(G.corona H).qec = coronaPsiInv H G.qec`. -/
theorem connected_qec_corona_eq_coronaPsiInv_of_isEmpty_pathGraph_three_embedding
    {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂] [Nonempty V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected)
    (hEmpty : IsEmpty (pathGraph 3 ↪g H)) :
    (G.corona H).qec = coronaPsiInv H G.qec := by
  classical
  have heq := (isEmpty_pathGraph_three_embedding_iff_equivalence H).mp hEmpty
  have hge := neg_one_le_sInf_spectrum_adjMatrix_of_equivalence heq
  have hstar := neg_one_le_coronaLambdaStar_of_isEmpty_pathGraph_three_embedding hEmpty
  have hlt : -2 - coronaPsiInv H G.qec < sInf (spectrum ℝ (H.adjMatrix ℝ)) := by
    linarith [coronaLambdaStar_lt_coronaPsiInv H G.qec]
  exact connected_qec_corona_eq_coronaPsiInv_of_lt_sInf hG hlt
end InducedPathThree

/-! ### 8. Intended-Domain Non-Vacuity Witness on $K_{2,3} \odot P_3$ -/

section NonVacuityWitness
/-- Joint intended-domain non-vacuity witness on the non-QE base graph
`G = completeBipartiteGraph (Fin 2) (Fin 3)` (`0 < G.qec`) and the non-regular fiber graph
`H = pathGraph 3` (`sInf (spectrum ℝ (H.adjMatrix ℝ)) = -Real.sqrt 2`), simultaneously satisfying
all hypotheses of `connected_qec_corona_eq_coronaPsiInv_of_neg_two_le_sInf_of_nonneg` and
`connected_qec_corona_eq_coronaPsiInv_of_lt_sInf` while failing `-Real.sqrt 2 < sInf`. -/
theorem qec_corona_completeBipartiteGraph_two_three_pathGraph_three :
    let G := completeBipartiteGraph (Fin 2) (Fin 3); let H := pathGraph 3
    G.Connected ∧ 0 < G.qec ∧ ¬ (∃ d : ℕ, H.IsRegularOfDegree d) ∧
      sInf (spectrum ℝ (H.adjMatrix ℝ)) = -Real.sqrt 2 ∧
      -2 ≤ sInf (spectrum ℝ (H.adjMatrix ℝ)) ∧
      -2 - coronaPsiInv H G.qec < sInf (spectrum ℝ (H.adjMatrix ℝ)) ∧
      -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ) ∧
      (G.corona H).qec = coronaPsiInv H G.qec := by
  let G := completeBipartiteGraph (Fin 2) (Fin 3); let H := pathGraph 3
  have hconn : G.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hr : ∀ z : Fin 2 ⊕ Fin 3, G.Reachable (Sum.inl 0) z := by
      rintro (i | j)
      · fin_cases i
        · exact Reachable.rfl
        · exact (Walk.cons (Or.inl ⟨rfl, rfl⟩ : G.Adj (Sum.inl 0) (Sum.inr 0))
            (Walk.cons (Or.inr ⟨rfl, rfl⟩) .nil)).reachable
      · exact SimpleGraph.Adj.reachable (G := G) (Or.inl ⟨rfl, rfl⟩)
    exact (hr x).symm.trans (hr y)
  have hqec_pos : 0 < G.qec := qec_completeBipartiteGraph_two_three_pos
  have hnonreg : ¬ (∃ d : ℕ, H.IsRegularOfDegree d) := by
    rintro ⟨d, hd⟩; exact (by decide : H.degree 0 ≠ H.degree 1)
      ((hd.degree_eq 0).trans (hd.degree_eq 1).symm)
  have hsInf : sInf (spectrum ℝ (H.adjMatrix ℝ)) = -Real.sqrt 2 :=
    sInf_spectrum_adjMatrix_pathGraph_three
  have hsqrt_lt : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 2 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hmin : -2 ≤ sInf (spectrum ℝ (H.adjMatrix ℝ)) := by linarith
  have hpsi_pos : 0 < coronaPsiInv H G.qec :=
    (coronaPsiInv_zero_eq_zero_of_neg_two_le_sInf hmin) ▸ (strictMono_coronaPsiInv H) hqec_pos
  have hlt : -2 - coronaPsiInv H G.qec < sInf (spectrum ℝ (H.adjMatrix ℝ)) := by linarith
  have hev : -2 - coronaPsiInv H G.qec ∉ spectrum ℝ (H.adjMatrix ℝ) := fun hm ↦
    not_le_of_gt hlt ((isLeast_sInf_spectrum_adjMatrix H).2 hm)
  exact ⟨hconn, hqec_pos, hnonreg, hsInf, hmin, hlt, hev,
    connected_qec_corona_eq_coronaPsiInv_of_neg_two_le_sInf_of_nonneg hconn hev hmin hqec_pos.le⟩
end NonVacuityWitness

end Papers.arxiv_2512_17258
