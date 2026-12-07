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

public import PaperLib.Combinatorics.DistanceSpectrum.QuadraticEmbedding
public import Papers.arxiv_2512_17258.CoronaDistance
public import Papers.arxiv_2512_17258.MatrixPsi

/-!
# QEC Bounds, Lagrange Multiplier Reduction, and Graph $\omega$ / $\psi$ Functions for Corona Graphs

This module formalizes the isometric lower bounds, zero-sum quadratic decomposition, QE-class
closure, Lagrange stationary equation reduction, and graph-level $\omega_H$ / $\psi_H$ /
$\psi_{H*}^{-1}$ theory for Ferdi, Edy Tri Baskoro, Nobuaki Obata, and Aditya Purwa Santika,
*Quadratic Embedding Constants of Corona Graphs*
(`FBOS_QEC_CoronaGraph_20251219.tex`, Subsections 2.2 and 4.1).

## Main declarations

- **Isometric lower bounds on `QEC(G ⊙ H)`**: `Papers.arxiv_2512_17258.le_qec_corona_left`,
  `Papers.arxiv_2512_17258.le_qec_corona_join_completeGraph_unit`,
  `Papers.arxiv_2512_17258.connected_neg_two_add_sqrt_two_le_qec_corona`,
  `Papers.arxiv_2512_17258.connected_max_le_qec_corona`.
- **Zero-sum quadratic decomposition and `QEC(G ⊙ H) = 0`**:
  `Papers.arxiv_2512_17258.connected_dotProduct_distanceMatrix_corona_of_sum_eq_zero`,
  `Papers.arxiv_2512_17258.connected_isOfQEClass_corona`,
  `Papers.arxiv_2512_17258.connected_qec_corona_nonpos`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_zero_of_left`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_zero_of_right`,
  `Papers.arxiv_2512_17258.connected_qec_corona_eq_zero`.
- **Variational Lagrange spectrum of `G ⊙ H`**:
  `Papers.arxiv_2512_17258.isGreatest_qecLagrangeSpectrum_corona`,
  `Papers.arxiv_2512_17258.qec_corona_eq_sSup_qecLagrangeSpectrum`,
  `Papers.arxiv_2512_17258.isGreatest_qecLagrangeSpectrum_corona_inter_Ici`,
  `Papers.arxiv_2512_17258.qec_corona_eq_sSup_qecLagrangeSpectrum_inter_Ici`.
- **Fiber decomposition and reformulated basic equations**:
  `Papers.arxiv_2512_17258.coronaDecompEquiv`,
  `Papers.arxiv_2512_17258.connected_distanceMatrix_corona_sub_smul_eq_iff`,
  `Papers.arxiv_2512_17258.IsCoronaBasicSolution`,
  `Papers.arxiv_2512_17258.isCoronaBasicSolution_def`,
  `Papers.arxiv_2512_17258.isCoronaBasicSolution_iff`,
  `Papers.arxiv_2512_17258.IsCoronaBasicSolution.sum_allOnesMatrix_mulVec`,
  `Papers.arxiv_2512_17258.connected_isQECLagrangeSolution_corona_iff_isCoronaBasicSolution`,
  `Papers.arxiv_2512_17258.connected_isQECLagrangeSolution_corona_coronaDecompEquiv_symm_iff`,
  `Papers.arxiv_2512_17258.connected_qecLagrangeSpectrum_corona_eq`.
- **Canonical adjacency spectrum, main eigenvalues, and graph $\omega_H$, $\psi_H$,
  $\psi_{H*}^{-1}$**: `spectrum ℝ (H.adjMatrix ℝ)`, `SimpleGraph.mainEigenvalues`,
  `Papers.arxiv_2512_17258.coronaMainOtherCount`,
  `Papers.arxiv_2512_17258.coronaMainAugOrderEmb`,
  `Papers.arxiv_2512_17258.coronaOmegaPoles`, `Papers.arxiv_2512_17258.coronaOmega`,
  `Papers.arxiv_2512_17258.coronaOmegaZeroSet`, `Papers.arxiv_2512_17258.coronaOmegaZero`,
  `Papers.arxiv_2512_17258.coronaLambdaStar`, `Papers.arxiv_2512_17258.coronaPsi`,
  `Papers.arxiv_2512_17258.coronaPsiInv`,
  `Papers.arxiv_2512_17258.finite_spectrum_adjMatrix`,
  `Papers.arxiv_2512_17258.mainEigenvalues_subset_spectrum_adjMatrix`,
  `Papers.arxiv_2512_17258.nonempty_mainEigenvalues`,
  `Papers.arxiv_2512_17258.nonempty_spectrum_adjMatrix`,
  `Papers.arxiv_2512_17258.isLeast_sInf_spectrum_adjMatrix`,
  `Papers.arxiv_2512_17258.isGreatest_sSup_spectrum_adjMatrix`,
  `Papers.arxiv_2512_17258.mainEigenvalues_ne_singleton_neg_two`,
  `Papers.arxiv_2512_17258.one_le_coronaMainOtherCount`,
  `Papers.arxiv_2512_17258.one_le_matrixMainOtherCount_adjMatrix`,
  `Papers.arxiv_2512_17258.sSup_spectrum_adjMatrix_eq_adjSpectralRadius`,
  `Papers.arxiv_2512_17258.sSup_spectrum_adjMatrix_mem_mainEigenvalues`,
  `Papers.arxiv_2512_17258.coronaOmega_eq_one_add_mul_resolvent`,
  `Papers.arxiv_2512_17258.analyticAt_coronaOmega`,
  `Papers.arxiv_2512_17258.ncard_coronaOmegaZeroSet`,
  `Papers.arxiv_2512_17258.isGreatest_coronaOmegaZeroSet_coronaLambdaStar`,
  `Papers.arxiv_2512_17258.coronaLambdaStar_mem_Ioo`,
  `Papers.arxiv_2512_17258.coronaPsi_eq_div_coronaOmega`,
  `Papers.arxiv_2512_17258.analyticAt_coronaPsi`,
  `Papers.arxiv_2512_17258.bijOn_coronaPsi_Ioi`,
  `Papers.arxiv_2512_17258.strictMono_coronaPsiInv`,
  `Papers.arxiv_2512_17258.coronaLambdaStar_lt_coronaPsiInv`,
  `Papers.arxiv_2512_17258.coronaPsi_coronaPsiInv`,
  `Papers.arxiv_2512_17258.coronaPsiInv_coronaPsi`,
  `Papers.arxiv_2512_17258.analyticAt_coronaPsiInv`,
  `Papers.arxiv_2512_17258.tendsto_coronaPsiInv_atBot`,
  `Papers.arxiv_2512_17258.tendsto_coronaPsiInv_atTop`,
  `Papers.arxiv_2512_17258.coronaPsiInv_zero`,
  `Papers.arxiv_2512_17258.isGreatest_coronaPsi_eq_coronaPsiInv`,
  `Papers.arxiv_2512_17258.isGreatest_notMem_and_coronaPsi_eq_coronaPsiInv`,
  `Papers.arxiv_2512_17258.coronaPsiInv_eq_sSup`,
  `Papers.arxiv_2512_17258.qec_corona_completeBipartiteGraph_two_two_completeGraph`.

## Source correspondence

Corresponds to `FBOS_QEC_CoronaGraph_20251219.tex`:
- Subsection 2.2 (`lines 508–802`):
  - `\label{01lem:lower bound}`, `\label{02eqn:lower bound}`:
    `Papers.arxiv_2512_17258.le_qec_corona_left`,
    `Papers.arxiv_2512_17258.le_qec_corona_join_completeGraph_unit`,
    `Papers.arxiv_2512_17258.connected_neg_two_add_sqrt_two_le_qec_corona`,
    `Papers.arxiv_2512_17258.connected_max_le_qec_corona`.
  - `\label{01prop:QEC=0}`:
    `Papers.arxiv_2512_17258.connected_dotProduct_distanceMatrix_corona_of_sum_eq_zero`,
    `Papers.arxiv_2512_17258.connected_isOfQEClass_corona`,
    `Papers.arxiv_2512_17258.connected_qec_corona_nonpos`,
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_zero_of_left`,
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_zero_of_right`,
    `Papers.arxiv_2512_17258.connected_qec_corona_eq_zero`.
  - `\label{02prop:starting expression for QEC}`,
    `\label{02eqn:QEC by lower bound q_0}`:
    `Papers.arxiv_2512_17258.isGreatest_qecLagrangeSpectrum_corona`,
    `Papers.arxiv_2512_17258.qec_corona_eq_sSup_qecLagrangeSpectrum`,
    `Papers.arxiv_2512_17258.isGreatest_qecLagrangeSpectrum_corona_inter_Ici`,
    `Papers.arxiv_2512_17258.qec_corona_eq_sSup_qecLagrangeSpectrum_inter_Ici`.
  - `\label{02eqn:expansion of f in C(V)}`,
    `\label{02eqn:basic equation (11)}`–`\label{02eqn:basic equation (14)}`:
    `Papers.arxiv_2512_17258.coronaDecompEquiv`,
    `Papers.arxiv_2512_17258.connected_distanceMatrix_corona_sub_smul_eq_iff`,
    `Papers.arxiv_2512_17258.IsCoronaBasicSolution`,
    `Papers.arxiv_2512_17258.connected_isQECLagrangeSolution_corona_iff_isCoronaBasicSolution`,
    `Papers.arxiv_2512_17258.connected_qecLagrangeSpectrum_corona_eq`.
- Subsection 4.1 (`lines 1326–1431`):
  - `\label{04lem:main eigen is only -2}`:
    `Papers.arxiv_2512_17258.nonempty_mainEigenvalues`,
    `Papers.arxiv_2512_17258.mainEigenvalues_ne_singleton_neg_two`,
    `Papers.arxiv_2512_17258.one_le_coronaMainOtherCount`,
    `Papers.arxiv_2512_17258.sSup_spectrum_adjMatrix_mem_mainEigenvalues`.
  - `\label{03eqn:def of omega(lambda) for H}`,
    `\label{04eqn:inverse of psi_H}`:
    `Papers.arxiv_2512_17258.coronaOmega_eq_one_add_mul_resolvent`,
    `Papers.arxiv_2512_17258.ncard_coronaOmegaZeroSet`,
    `Papers.arxiv_2512_17258.coronaOmegaZero_mem_Ioo`,
    `Papers.arxiv_2512_17258.coronaLambdaStar_mem_Ioo`,
    `Papers.arxiv_2512_17258.coronaPsi_eq_div_coronaOmega`,
    `Papers.arxiv_2512_17258.bijOn_coronaPsi_Ioi`,
    `Papers.arxiv_2512_17258.strictMono_coronaPsiInv`,
    `Papers.arxiv_2512_17258.tendsto_coronaPsiInv_atBot`,
    `Papers.arxiv_2512_17258.tendsto_coronaPsiInv_atTop`,
    `Papers.arxiv_2512_17258.coronaPsiInv_zero`,
    `Papers.arxiv_2512_17258.isGreatest_coronaPsi_eq_coronaPsiInv`,
    `Papers.arxiv_2512_17258.coronaPsiInv_eq_sSup`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_17258

open Filter Set SimpleGraph Matrix
open scoped Matrix Topology

/-! ### 1. Isometric Lower Bounds on `QEC(G ⊙ H)` -/

section LowerBounds

/-- Isometric base lower bound `G.qec ≤ (G.corona H).qec`. -/
theorem le_qec_corona_left {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) : G.qec ≤ (G.corona H).qec :=
  qec_le_of_dist_eq (Embedding.coronaInl G H).toEmbedding (dist_coronaInl G H)

/-- Isometric cone lower bound `((completeGraph Unit).join H).qec ≤ (G.corona H).qec`. -/
theorem le_qec_corona_join_completeGraph_unit {V₁ V₂ : Type*} [Fintype V₁] [Nonempty V₁]
    [Fintype V₂] [Nonempty V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂) :
    ((completeGraph Unit).join H).qec ≤ (G.corona H).qec := by
  obtain ⟨i⟩ := ‹Nonempty V₁›
  obtain ⟨x⟩ := ‹Nonempty V₂›
  have : Nontrivial (Unit ⊕ V₂) := ⟨⟨Sum.inl (), Sum.inr x, Sum.inl_ne_inr⟩⟩
  exact qec_le_of_dist_eq (coronaConeEmbedding G H i).toEmbedding (dist_coronaConeEmbedding G H i)

/-- Isometric `P₄` lower bound `-2 + √2 ≤ (G.corona H).qec` for connected `G`. -/
theorem connected_neg_two_add_sqrt_two_le_qec_corona {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) :
    -2 + Real.sqrt 2 ≤ (G.corona H).qec := by
  obtain ⟨e, he⟩ := exists_isometric_fin_four_embedding_corona H hG
  exact qec_pathGraph_four ▸ qec_le_of_dist_eq e he

/-- Combined lower bound on `(G.corona H).qec` for connected `G`. -/
theorem connected_max_le_qec_corona {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) :
    max (max (-2 + Real.sqrt 2) G.qec) ((completeGraph Unit).join H).qec ≤ (G.corona H).qec :=
  max_le (max_le (connected_neg_two_add_sqrt_two_le_qec_corona H hG) (le_qec_corona_left G H))
    (le_qec_corona_join_completeGraph_unit G H)

end LowerBounds

/-! ### 2. Zero-Sum Quadratic Form Decomposition and Vanishing QEC -/

section ZeroSumDecomposition

private lemma dotProduct_cone_zero_sum {V₂ : Type*} [Fintype V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (b : V₂ → ℝ) :
    let g : Unit ⊕ V₂ → ℝ := Sum.elim (fun _ ↦ -∑ x : V₂, b x) b
    dotProduct g ((((completeGraph Unit).join H).distanceMatrix ℝ) *ᵥ g) =
      -∑ x : V₂, b x * (2 * b x + (H.adjMatrix ℝ *ᵥ b) x) := by
  classical
  intro g
  have hg0 : allOnesMatrix (Unit ⊕ V₂) ℝ *ᵥ g = 0 := by
    ext u
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, g]
  rw [distanceMatrix_join_completeGraph_unit H, two_nsmul, two_nsmul, Matrix.sub_mulVec,
    Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hg0, add_zero, Matrix.one_mulVec]
  have hinl : (((completeGraph Unit).join H).adjMatrix ℝ *ᵥ g) (Sum.inl ()) = ∑ y : V₂, b y := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply, g]
  have hinr : ∀ x : V₂, (((completeGraph Unit).join H).adjMatrix ℝ *ᵥ g) (Sum.inr x) =
      -(∑ y : V₂, b y) + (H.adjMatrix ℝ *ᵥ b) x := fun x ↦ by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, adjMatrix_apply, g]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Pi.sub_apply, Pi.add_apply,
    Pi.zero_apply, hinl, hinr, g, Sum.elim_inl, Sum.elim_inr]
  have hsum : ∑ x : V₂, b x * (0 - (b x + b x) - (-(∑ y : V₂, b y) + (H.adjMatrix ℝ *ᵥ b) x)) =
      (∑ x : V₂, b x) * (∑ y : V₂, b y) -
        ∑ x : V₂, b x * (2 * b x + (H.adjMatrix ℝ *ᵥ b) x) := by
    trans (∑ x : V₂, b x * ∑ y : V₂, b y) -
        ∑ x : V₂, b x * (2 * b x + (H.adjMatrix ℝ *ᵥ b) x)
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    · rw [← Finset.sum_mul]
  rw [hsum]
  ring

/-- Zero-sum distance quadratic form decomposition for `G.corona H` when `G` is connected:
every zero-sum vector `f : V₁ ⊕ (V₁ × V₂) → ℝ` decomposes into its fiber-total base vector
`S : V₁ → ℝ` (`∑ i, S i = 0`) and zero-sum cone vectors `g i : Unit ⊕ V₂ → ℝ` satisfying
`⟨f, D_{G ⊙ H} f⟩ = ⟨S, D_G S⟩ + ∑ i, ⟨g i, D_{K₁ + H} (g i)⟩`. -/
theorem connected_dotProduct_distanceMatrix_corona_of_sum_eq_zero
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) {f : V₁ ⊕ (V₁ × V₂) → ℝ} (hf : ∑ z, f z = 0) :
    let S : V₁ → ℝ := fun i ↦ f (Sum.inl i) + ∑ x : V₂, f (Sum.inr (i, x))
    let g : V₁ → Unit ⊕ V₂ → ℝ := fun i ↦
      Sum.elim (fun _ ↦ -∑ x : V₂, f (Sum.inr (i, x))) (fun x ↦ f (Sum.inr (i, x)))
    (∑ i, S i = 0) ∧ (∀ i, ∑ u, g i u = 0) ∧
      dotProduct f (((G.corona H).distanceMatrix ℝ) *ᵥ f) =
        dotProduct S ((G.distanceMatrix ℝ) *ᵥ S) +
          ∑ i : V₁, dotProduct (g i) ((((completeGraph Unit).join H).distanceMatrix ℝ) *ᵥ g i) := by
  classical
  let a : V₁ → ℝ := fun i ↦ f (Sum.inl i)
  let b : V₁ → V₂ → ℝ := fun i x ↦ f (Sum.inr (i, x))
  let B : V₁ → ℝ := fun i ↦ ∑ x : V₂, b i x
  let S : V₁ → ℝ := fun i ↦ a i + B i
  let g : V₁ → Unit ⊕ V₂ → ℝ := fun i ↦ Sum.elim (fun _ ↦ -B i) (b i)
  have hf' := hf
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hf'
  have hS : ∑ i : V₁, S i = 0 := by simpa only [S, a, B, b, Finset.sum_add_distrib] using hf'
  have hg : ∀ i : V₁, ∑ u : Unit ⊕ V₂, g i u = 0 := fun i ↦ by simp [g, B, Fintype.sum_sum_type]
  refine ⟨hS, hg, ?_⟩
  have hinl : ∀ i : V₁, ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inl i) =
      (G.distanceMatrix ℝ *ᵥ S) i + ∑ j : V₁, B j := fun i ↦ by
    rw [distanceMatrix_corona_mulVec_inl H hG f i]
    simp only [Matrix.mulVec, dotProduct, allOnesMatrix_apply, one_mul, S, a, B, b, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y j ↦ b j y),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun y j ↦ G.distanceMatrix ℝ i j * b j y)]
    ring
  have hinr : ∀ (i : V₁) (x : V₂), ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inr (i, x)) =
      ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inl i) -
        (2 * b i x + (H.adjMatrix ℝ *ᵥ b i) x) := fun i x ↦ by
    have hsub := distanceMatrix_corona_mulVec_inr_sub_inl H hG f i x
    have hall : (allOnesMatrix V₁ ℝ *ᵥ a) i +
        ∑ y : V₂, (allOnesMatrix V₁ ℝ *ᵥ fun j ↦ b j y) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, allOnesMatrix_apply, one_mul]
      rw [Finset.sum_comm]
      simpa only [S, B, Finset.sum_add_distrib] using hS
    dsimp only [a, b] at hall ⊢
    linarith
  have hfiber : ∀ i : V₁, a i * ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inl i) +
        ∑ x : V₂, b i x * ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inr (i, x)) =
      S i * (G.distanceMatrix ℝ *ᵥ S) i + S i * (∑ j : V₁, B j) +
        dotProduct (g i) ((((completeGraph Unit).join H).distanceMatrix ℝ) *ᵥ g i) := fun i ↦ by
    rw [dotProduct_cone_zero_sum H (b i)]
    simp_rw [hinr i, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hinl i]
    dsimp only [S, B]
    ring
  change (∑ z : V₁ ⊕ (V₁ × V₂), f z * ((G.corona H).distanceMatrix ℝ *ᵥ f) z) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ i : V₁, a i * ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inl i)) +
      (∑ i : V₁, ∑ x : V₂, b i x * ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inr (i, x))) = _
  rw [← Finset.sum_add_distrib]
  simp_rw [hfiber, Finset.sum_add_distrib, ← Finset.sum_mul, hS, zero_mul, add_zero]
  rfl

/-- Closure of the QE class under the corona product: if `G` is connected and both `G` and
`(completeGraph Unit).join H` belong to the QE class, then `G.corona H` belongs to the QE class. -/
theorem connected_isOfQEClass_corona {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected)
    (hG_qe : G.IsOfQEClass) (hH_qe : ((completeGraph Unit).join H).IsOfQEClass) :
    (G.corona H).IsOfQEClass := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  rw [isOfQEClass_iff_isConditionallyNegDef_distanceMatrix,
    isConditionallyNegDef_distanceMatrix_iff_forall_zero_sum] at hG_qe hH_qe ⊢
  intro f hf
  obtain ⟨hS, hg, hquad⟩ := connected_dotProduct_distanceMatrix_corona_of_sum_eq_zero H hG hf
  rw [hquad]
  exact add_nonpos (hG_qe _ hS) (Finset.sum_nonpos fun i _ ↦ hH_qe _ (hg i))

/-- If `G` is connected on nontrivial `V₁`, `V₂` is nonempty, `G.qec ≤ 0`, and
`((completeGraph Unit).join H).qec ≤ 0`, then `(G.corona H).qec ≤ 0`. -/
theorem connected_qec_corona_nonpos {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected)
    (hG0 : G.qec ≤ 0) (hH0 : ((completeGraph Unit).join H).qec ≤ 0) : (G.corona H).qec ≤ 0 := by
  obtain ⟨x⟩ := ‹Nonempty V₂›
  have : Nontrivial (Unit ⊕ V₂) := ⟨⟨Sum.inl (), Sum.inr x, Sum.inl_ne_inr⟩⟩
  have : Nontrivial (V₁ ⊕ (V₁ × V₂)) := Sum.inl_injective.nontrivial
  rw [← isOfQEClass_iff_qec_le_zero] at hG0 hH0 ⊢
  exact connected_isOfQEClass_corona hG hG0 hH0

/-- Vanishing QEC of `G.corona H` when `G` is connected, `G.qec = 0`, and
`((completeGraph Unit).join H).qec ≤ 0`. -/
theorem connected_qec_corona_eq_zero_of_left {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected)
    (hG0 : G.qec = 0) (hH0 : ((completeGraph Unit).join H).qec ≤ 0) : (G.corona H).qec = 0 :=
  le_antisymm (connected_qec_corona_nonpos hG hG0.le hH0) (hG0 ▸ le_qec_corona_left G H)

/-- Vanishing QEC of `G.corona H` when `G` is connected, `G.qec ≤ 0`, and
`((completeGraph Unit).join H).qec = 0`. -/
theorem connected_qec_corona_eq_zero_of_right {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected)
    (hG0 : G.qec ≤ 0) (hH0 : ((completeGraph Unit).join H).qec = 0) : (G.corona H).qec = 0 :=
  le_antisymm (connected_qec_corona_nonpos hG hG0 hH0.le)
    (hH0 ▸ le_qec_corona_join_completeGraph_unit G H)

/-- Boundary vanishing criterion for `(G.corona H).qec` under `G.Connected`. -/
theorem connected_qec_corona_eq_zero {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] [Nonempty V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} (hG : G.Connected)
    (h : (G.qec = 0 ∧ ((completeGraph Unit).join H).qec ≤ 0) ∨
      (G.qec ≤ 0 ∧ ((completeGraph Unit).join H).qec = 0)) : (G.corona H).qec = 0 :=
  h.elim (fun ⟨h1, h2⟩ ↦ connected_qec_corona_eq_zero_of_left hG h1 h2)
    (fun ⟨h1, h2⟩ ↦ connected_qec_corona_eq_zero_of_right hG h1 h2)

end ZeroSumDecomposition

/-! ### 3. Variational Lagrange Multiplier Characterization of `QEC(G ⊙ H)` -/

section CoronaLagrangeMax

/-- Whenever `V₁` is nontrivial and finite and `V₂` is finite, `(G.corona H).qec` is the greatest
element of `(G.corona H).qecLagrangeSpectrum`. -/
theorem isGreatest_qecLagrangeSpectrum_corona {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂) :
    IsGreatest (G.corona H).qecLagrangeSpectrum (G.corona H).qec := by
  have : Nontrivial (V₁ ⊕ (V₁ × V₂)) := Sum.inl_injective.nontrivial
  exact (G.corona H).isGreatest_qecLagrangeSpectrum

/-- Whenever `V₁` is nontrivial and finite and `V₂` is finite, `(G.corona H).qec` equals the
supremum of `(G.corona H).qecLagrangeSpectrum`. -/
theorem qec_corona_eq_sSup_qecLagrangeSpectrum {V₁ V₂ : Type*} [Fintype V₁] [Nontrivial V₁]
    [Fintype V₂] (G : SimpleGraph V₁) (H : SimpleGraph V₂) :
    (G.corona H).qec = sSup (G.corona H).qecLagrangeSpectrum := by
  have : Nontrivial (V₁ ⊕ (V₁ × V₂)) := Sum.inl_injective.nontrivial
  exact (G.corona H).qec_eq_sSup_qecLagrangeSpectrum

/-- Lower-bounded Lagrange multiplier maximum characterization for `G.corona H` above `q₀`. -/
theorem isGreatest_qecLagrangeSpectrum_corona_inter_Ici {V₁ V₂ : Type*} [Fintype V₁]
    [Nontrivial V₁] [Fintype V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} {q₀ : ℝ}
    (hq₀ : q₀ ≤ (G.corona H).qec) :
    IsGreatest ((G.corona H).qecLagrangeSpectrum ∩ Set.Ici q₀) (G.corona H).qec := by
  have : Nontrivial (V₁ ⊕ (V₁ × V₂)) := Sum.inl_injective.nontrivial
  exact (G.corona H).isGreatest_qecLagrangeSpectrum_inter_Ici hq₀

/-- Lower-bounded Lagrange multiplier supremum formula for `G.corona H` above `q₀`. -/
theorem qec_corona_eq_sSup_qecLagrangeSpectrum_inter_Ici {V₁ V₂ : Type*} [Fintype V₁]
    [Nontrivial V₁] [Fintype V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} {q₀ : ℝ}
    (hq₀ : q₀ ≤ (G.corona H).qec) :
    (G.corona H).qec = sSup ((G.corona H).qecLagrangeSpectrum ∩ Set.Ici q₀) := by
  have : Nontrivial (V₁ ⊕ (V₁ × V₂)) := Sum.inl_injective.nontrivial
  exact (G.corona H).qec_eq_sSup_qecLagrangeSpectrum_inter_Ici hq₀

end CoronaLagrangeMax

/-! ### 4. Canonical Fiber Decomposition and Reformulated Basic Equations -/

section BasicEquations

/-- Canonical equivalence `(V₁ ⊕ (V₁ × V₂) → ℝ) ≃ (V₁ → ℝ) × (V₂ → V₁ → ℝ)` decomposing `f` on
`G.corona H` into `ξ₀ i = f (Sum.inl i)` and `ξ x i = f (Sum.inr (i, x))`. -/
@[expose] def coronaDecompEquiv (V₁ V₂ : Type*) :
    (V₁ ⊕ (V₁ × V₂) → ℝ) ≃ (V₁ → ℝ) × (V₂ → V₁ → ℝ) where
  toFun f := (fun i ↦ f (Sum.inl i), fun x i ↦ f (Sum.inr (i, x)))
  invFun p := Sum.elim p.1 (fun q ↦ p.2 q.2 q.1)
  left_inv f := by ext (i | ⟨i, x⟩) <;> rfl
  right_inv p := by ext <;> rfl

theorem coronaDecompEquiv_def (V₁ V₂ : Type*) (f : V₁ ⊕ (V₁ × V₂) → ℝ) :
    coronaDecompEquiv V₁ V₂ f = (fun i ↦ f (Sum.inl i), fun x i ↦ f (Sum.inr (i, x))) := rfl

@[simp, grind =] theorem coronaDecompEquiv_apply_fst {V₁ V₂ : Type*} (f : V₁ ⊕ (V₁ × V₂) → ℝ)
    (i : V₁) : (coronaDecompEquiv V₁ V₂ f).1 i = f (Sum.inl i) := rfl

@[simp, grind =] theorem coronaDecompEquiv_apply_snd {V₁ V₂ : Type*} (f : V₁ ⊕ (V₁ × V₂) → ℝ)
    (x : V₂) (i : V₁) : (coronaDecompEquiv V₁ V₂ f).2 x i = f (Sum.inr (i, x)) := rfl

@[simp, grind =] theorem coronaDecompEquiv_symm_apply_inl {V₁ V₂ : Type*}
    (p : (V₁ → ℝ) × (V₂ → V₁ → ℝ)) (i : V₁) :
    (coronaDecompEquiv V₁ V₂).symm p (Sum.inl i) = p.1 i := rfl

@[simp, grind =] theorem coronaDecompEquiv_symm_apply_inr {V₁ V₂ : Type*}
    (p : (V₁ → ℝ) × (V₂ → V₁ → ℝ)) (q : V₁ × V₂) :
    (coronaDecompEquiv V₁ V₂).symm p (Sum.inr q) = p.2 q.2 q.1 := rfl

/-- Componentwise reformulation of `(G.corona H).distanceMatrix ℝ *ᵥ f - lam • f = (mu / 2) • 1`
for connected `G` in terms of `ξ₀ i = f (Sum.inl i)` and `ξ x i = f (Sum.inr (i, x))`. -/
theorem connected_distanceMatrix_corona_sub_smul_eq_iff
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂] {G : SimpleGraph V₁}
    (H : SimpleGraph V₂) [DecidableRel H.Adj] (hG : G.Connected)
    (f : V₁ ⊕ (V₁ × V₂) → ℝ) (lam mu : ℝ) :
    (G.corona H).distanceMatrix ℝ *ᵥ f - lam • f = (mu / 2) • 1 ↔
      let ξ₀ : V₁ → ℝ := fun i ↦ f (Sum.inl i)
      let ξ : V₂ → V₁ → ℝ := fun x i ↦ f (Sum.inr (i, x))
      G.distanceMatrix ℝ *ᵥ ξ₀ - lam • ξ₀ +
          ∑ x : V₂, (G.distanceMatrix ℝ *ᵥ ξ x + allOnesMatrix V₁ ℝ *ᵥ ξ x) = (mu / 2) • 1 ∧
        ∀ x : V₂, allOnesMatrix V₁ ℝ *ᵥ ξ₀ + lam • ξ₀ + ∑ y : V₂, allOnesMatrix V₁ ℝ *ᵥ ξ y -
          ∑ y : V₂, (H.adjMatrix ℝ + (2 + lam) • 1) x y • ξ y = 0 := by
  let ξ₀ : V₁ → ℝ := fun i ↦ f (Sum.inl i)
  let ξ : V₂ → V₁ → ℝ := fun x i ↦ f (Sum.inr (i, x))
  have hshift : ∀ (x : V₂) (i : V₁),
      (∑ y : V₂, (H.adjMatrix ℝ + (2 + lam) • 1) x y • ξ y) i =
        (H.adjMatrix ℝ *ᵥ fun y ↦ ξ y i) x + (2 + lam) * ξ x i := fun x i ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, add_mul, Finset.sum_add_distrib, Matrix.mulVec, dotProduct]
    congr 1
    simp [mul_ite, ite_mul]
  have hbase_pt : ∀ i : V₁,
      ((G.corona H).distanceMatrix ℝ *ᵥ f - lam • f) (Sum.inl i) =
        (G.distanceMatrix ℝ *ᵥ ξ₀ - lam • ξ₀ +
          ∑ x : V₂, (G.distanceMatrix ℝ *ᵥ ξ x + allOnesMatrix V₁ ℝ *ᵥ ξ x)) i := fun i ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [distanceMatrix_corona_mulVec_inl H hG f i]
    dsimp only [ξ₀, ξ]
    ring
  have hdiff_pt : ∀ (x : V₂) (i : V₁),
      ((G.corona H).distanceMatrix ℝ *ᵥ f - lam • f) (Sum.inr (i, x)) -
          ((G.corona H).distanceMatrix ℝ *ᵥ f - lam • f) (Sum.inl i) =
        (allOnesMatrix V₁ ℝ *ᵥ ξ₀ + lam • ξ₀ + ∑ y : V₂, allOnesMatrix V₁ ℝ *ᵥ ξ y -
          ∑ y : V₂, (H.adjMatrix ℝ + (2 + lam) • 1) x y • ξ y) i := fun x i ↦ by
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hshift x i]
    simp only [Finset.sum_apply]
    have hsub := distanceMatrix_corona_mulVec_inr_sub_inl H hG f i x
    dsimp only [ξ₀, ξ] at hsub ⊢
    linarith
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, fun x ↦ funext fun i ↦ ?_⟩
    · have hi := congrFun h (Sum.inl i)
      rw [hbase_pt i] at hi
      exact hi
    · have hinl := congrFun h (Sum.inl i)
      have hinr := congrFun h (Sum.inr (i, x))
      have hd := hdiff_pt x i
      rw [hinl, hinr] at hd
      simp only [Pi.smul_apply, Pi.one_apply, sub_self] at hd
      exact hd.symm
  · rintro ⟨h1, h2⟩
    ext (i | ⟨i, x⟩)
    · rw [hbase_pt i, congrFun h1 i]
      rfl
    · have hi := congrFun h1 i
      rw [← hbase_pt i] at hi
      have hx := congrFun (h2 x) i
      rw [← hdiff_pt x i, Pi.zero_apply] at hx
      have hrhs : (((mu / 2) • (1 : V₁ ⊕ (V₁ × V₂) → ℝ)) (Sum.inr (i, x))) =
          (((mu / 2) • (1 : V₁ → ℝ)) i) := rfl
      rw [hrhs, ← hi]
      linarith

/-- A tuple `(ξ₀, ξ, lam, mu)` is a *corona basic solution* for `(G, H)` if it satisfies the
reformulated stationary, fiber-coupling, zero-sum, and unit-norm equations for `G.corona H`. -/
def IsCoronaBasicSolution {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ)
    (lam mu : ℝ) : Prop := by
  classical
  exact G.distanceMatrix ℝ *ᵥ ξ₀ - allOnesMatrix V₁ ℝ *ᵥ ξ₀ - lam • ξ₀ +
      ∑ x : V₂, G.distanceMatrix ℝ *ᵥ ξ x = (mu / 2) • 1 ∧
    (∀ x : V₂, lam • ξ₀ = ∑ y : V₂, (H.adjMatrix ℝ + (2 + lam) • 1) x y • ξ y) ∧
    (∑ i : V₁, ξ₀ i) + (∑ x : V₂, ∑ i : V₁, ξ x i) = 0 ∧
    (∑ i : V₁, ξ₀ i ^ 2) + (∑ x : V₂, ∑ i : V₁, ξ x i ^ 2) = 1

theorem isCoronaBasicSolution_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) [DecidableRel H.Adj]
    (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (lam mu : ℝ) :
    IsCoronaBasicSolution G H ξ₀ ξ lam mu =
      (G.distanceMatrix ℝ *ᵥ ξ₀ - allOnesMatrix V₁ ℝ *ᵥ ξ₀ - lam • ξ₀ +
          ∑ x : V₂, G.distanceMatrix ℝ *ᵥ ξ x = (mu / 2) • 1 ∧
        (∀ x : V₂, lam • ξ₀ = ∑ y : V₂, (H.adjMatrix ℝ + (2 + lam) • 1) x y • ξ y) ∧
        (∑ i : V₁, ξ₀ i) + (∑ x : V₂, ∑ i : V₁, ξ x i) = 0 ∧
        (∑ i : V₁, ξ₀ i ^ 2) + (∑ x : V₂, ∑ i : V₁, ξ x i ^ 2) = 1) := by
  unfold IsCoronaBasicSolution
  convert rfl

@[simp, grind =] theorem isCoronaBasicSolution_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    {ξ₀ : V₁ → ℝ} {ξ : V₂ → V₁ → ℝ} {lam mu : ℝ} :
    IsCoronaBasicSolution G H ξ₀ ξ lam mu ↔
      G.distanceMatrix ℝ *ᵥ ξ₀ - allOnesMatrix V₁ ℝ *ᵥ ξ₀ - lam • ξ₀ +
          ∑ x : V₂, G.distanceMatrix ℝ *ᵥ ξ x = (mu / 2) • 1 ∧
        (∀ x : V₂, lam • ξ₀ = ∑ y : V₂, (H.adjMatrix ℝ + (2 + lam) • 1) x y • ξ y) ∧
        (∑ i : V₁, ξ₀ i) + (∑ x : V₂, ∑ i : V₁, ξ x i) = 0 ∧
        (∑ i : V₁, ξ₀ i ^ 2) + (∑ x : V₂, ∑ i : V₁, ξ x i ^ 2) = 1 := by
  rw [isCoronaBasicSolution_def]

private lemma sum_allOnesMatrix_mulVec_eq_neg_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (h0 : (∑ i : V₁, ξ₀ i) + (∑ x : V₂, ∑ i : V₁, ξ x i) = 0) :
    ∑ x : V₂, allOnesMatrix V₁ ℝ *ᵥ ξ x = -(allOnesMatrix V₁ ℝ *ᵥ ξ₀) := by
  ext j
  simp only [Finset.sum_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, allOnesMatrix_apply,
    one_mul]
  linarith

/-- In any corona basic solution, `∑ x, J_{V₁} ξ_x = -J_{V₁} ξ₀`. -/
theorem IsCoronaBasicSolution.sum_allOnesMatrix_mulVec {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} {ξ₀ : V₁ → ℝ} {ξ : V₂ → V₁ → ℝ} {lam mu : ℝ}
    (h : IsCoronaBasicSolution G H ξ₀ ξ lam mu) :
    ∑ x : V₂, allOnesMatrix V₁ ℝ *ᵥ ξ x = -(allOnesMatrix V₁ ℝ *ᵥ ξ₀) := by
  classical
  exact sum_allOnesMatrix_mulVec_eq_neg_iff ξ₀ ξ (isCoronaBasicSolution_iff.mp h).2.2.1

/-- Equivalence between QEC Lagrange stationary solutions `(f, lam, mu)` of `G.corona H` and
corona basic solutions `(ξ₀, ξ, lam, mu)` when `G` is connected. -/
theorem connected_isQECLagrangeSolution_corona_iff_isCoronaBasicSolution
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) (f : V₁ ⊕ (V₁ × V₂) → ℝ) (lam mu : ℝ) :
    (G.corona H).IsQECLagrangeSolution f lam mu ↔
      IsCoronaBasicSolution G H (fun i ↦ f (Sum.inl i)) (fun x i ↦ f (Sum.inr (i, x))) lam mu := by
  classical
  let ξ₀ : V₁ → ℝ := fun i ↦ f (Sum.inl i)
  let ξ : V₂ → V₁ → ℝ := fun x i ↦ f (Sum.inr (i, x))
  rw [isQECLagrangeSolution_iff_mulVec,
    connected_distanceMatrix_corona_sub_smul_eq_iff H hG f lam mu, isCoronaBasicSolution_iff]
  have hsum : (∑ z : V₁ ⊕ (V₁ × V₂), f z) = (∑ i : V₁, ξ₀ i) + ∑ x : V₂, ∑ i : V₁, ξ x i := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm]
  have hsq : (∑ z : V₁ ⊕ (V₁ × V₂), f z ^ 2) =
      (∑ i : V₁, ξ₀ i ^ 2) + ∑ x : V₂, ∑ i : V₁, ξ x i ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsum, hsq]
  constructor
  · rintro ⟨⟨heq1, heq2⟩, h0, h1⟩
    have hJ := sum_allOnesMatrix_mulVec_eq_neg_iff ξ₀ ξ h0
    refine ⟨?_, fun x ↦ ?_, h0, h1⟩
    · rw [Finset.sum_add_distrib, hJ] at heq1
      ext i
      have hi := congrFun heq1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
      linarith
    · have hx := heq2 x
      rw [hJ] at hx
      ext i
      have hi := congrFun hx i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi
      linarith
  · rintro ⟨heq1, heq2, h0, h1⟩
    have hJ := sum_allOnesMatrix_mulVec_eq_neg_iff ξ₀ ξ h0
    refine ⟨⟨?_, fun x ↦ ?_⟩, h0, h1⟩
    · rw [Finset.sum_add_distrib, hJ]
      ext i
      have hi := congrFun heq1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
      linarith
    · rw [hJ, ← heq2 x]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply]
      ring

/-- Equivalence between `IsQECLagrangeSolution` on `(coronaDecompEquiv V₁ V₂).symm (ξ₀, ξ)` and
`IsCoronaBasicSolution G H ξ₀ ξ lam mu` for connected `G`. -/
theorem connected_isQECLagrangeSolution_corona_coronaDecompEquiv_symm_iff
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (lam mu : ℝ) :
    (G.corona H).IsQECLagrangeSolution ((coronaDecompEquiv V₁ V₂).symm (ξ₀, ξ)) lam mu ↔
      IsCoronaBasicSolution G H ξ₀ ξ lam mu :=
  connected_isQECLagrangeSolution_corona_iff_isCoronaBasicSolution H hG _ lam mu

/-- Reformulated Lagrange multiplier spectrum of `G.corona H` for connected `G`. -/
theorem connected_qecLagrangeSpectrum_corona_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) :
    (G.corona H).qecLagrangeSpectrum =
      {lam : ℝ | ∃ (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (mu : ℝ),
        IsCoronaBasicSolution G H ξ₀ ξ lam mu} := by
  ext lam
  rw [mem_qecLagrangeSpectrum_iff]
  exact ⟨fun ⟨f, mu, hf⟩ ↦ ⟨_, _, mu,
      (connected_isQECLagrangeSolution_corona_iff_isCoronaBasicSolution H hG f lam mu).mp hf⟩,
    fun ⟨ξ₀, ξ, mu, hsol⟩ ↦ ⟨(coronaDecompEquiv V₁ V₂).symm (ξ₀, ξ), mu,
      (connected_isQECLagrangeSolution_corona_coronaDecompEquiv_symm_iff
        H hG ξ₀ ξ lam mu).mpr hsol⟩⟩

end BasicEquations

/-! ### 5. Graph-Level Eigenvalue Sets and $\omega$ / $\psi$ Functions -/

section GraphOmegaPsiDefs

variable {V₂ : Type*} [Fintype V₂]

/-- The count $k_H = |\mathrm{ev}_{\mathrm{M}}(A_H) \setminus \{-2\}|$ of main eigenvalues of `H`
distinct from `-2`. -/
noncomputable def coronaMainOtherCount (H : SimpleGraph V₂) : ℕ :=
  let _ := Classical.decRel H.Adj
  matrixMainOtherCount (H.adjMatrix ℝ)

theorem coronaMainOtherCount_def (H : SimpleGraph V₂) :
    coronaMainOtherCount H =
      let _ := Classical.decRel H.Adj
      matrixMainOtherCount (H.adjMatrix ℝ) := by rfl

@[simp] theorem matrixMainOtherCount_adjMatrix (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    matrixMainOtherCount (H.adjMatrix ℝ) = coronaMainOtherCount H := by
  unfold coronaMainOtherCount
  convert rfl

theorem coronaMainOtherCount_eq_ncard (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    coronaMainOtherCount H = (H.mainEigenvalues \ {-2}).ncard := by
  rw [← matrixMainOtherCount_adjMatrix H, matrixMainOtherCount_def,
    matrixMainEigenvalues_adjMatrix H]

/-- Ascending order embedding $\alpha_1 < \dots < \alpha_{k_H + 1}$ of
$\mathrm{ev}_{\mathrm{M}}(A_H) \cup \{-2\}$. -/
noncomputable def coronaMainAugOrderEmb (H : SimpleGraph V₂) :
    Fin (coronaMainOtherCount H + 1) ↪o ℝ :=
  let _ := Classical.decRel H.Adj
  (Fin.castOrderIso (congrArg (· + 1) (coronaMainOtherCount_def H))).toOrderEmbedding.trans
    (matrixMainAugOrderEmb (H.adjMatrix ℝ))

theorem coronaMainAugOrderEmb_def (H : SimpleGraph V₂) :
    coronaMainAugOrderEmb H =
      let _ := Classical.decRel H.Adj
      (Fin.castOrderIso (congrArg (· + 1) (coronaMainOtherCount_def H))).toOrderEmbedding.trans
        (matrixMainAugOrderEmb (H.adjMatrix ℝ)) := by rfl

private lemma matrixMainAugOrderEmb_eq_of_eq {A B : Matrix V₂ V₂ ℝ} (h : A = B)
    (i : Fin (matrixMainOtherCount A + 1)) :
    matrixMainAugOrderEmb A i =
      matrixMainAugOrderEmb B (Fin.cast (congrArg (fun M ↦ matrixMainOtherCount M + 1) h) i) := by
  cases h
  rfl

private lemma coronaMainAugOrderEmb_apply_eq (H : SimpleGraph V₂) [DecidableRel H.Adj]
    (i : Fin (coronaMainOtherCount H + 1)) :
    coronaMainAugOrderEmb H i =
      matrixMainAugOrderEmb (H.adjMatrix ℝ)
        (Fin.cast (congrArg (· + 1) (matrixMainOtherCount_adjMatrix H).symm) i) := by
  let A₀ : Matrix V₂ V₂ ℝ :=
    let _ := Classical.decRel H.Adj
    H.adjMatrix ℝ
  have hadj : A₀ = H.adjMatrix ℝ := by
    ext u v
    simp [A₀, adjMatrix_apply]
  rw [coronaMainAugOrderEmb_def]
  change matrixMainAugOrderEmb A₀
      (Fin.cast (congrArg (· + 1) (coronaMainOtherCount_def H)) i) =
    matrixMainAugOrderEmb (H.adjMatrix ℝ)
      (Fin.cast (congrArg (· + 1) (matrixMainOtherCount_adjMatrix H).symm) i)
  rw [matrixMainAugOrderEmb_eq_of_eq hadj]
  congr 1

@[simp] theorem range_coronaMainAugOrderEmb (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    Set.range (coronaMainAugOrderEmb H) = H.mainEigenvalues ∪ {-2} := by
  have hcomp : (coronaMainAugOrderEmb H : Fin (coronaMainOtherCount H + 1) → ℝ) =
      (matrixMainAugOrderEmb (H.adjMatrix ℝ)) ∘
        Fin.cast (congrArg (· + 1) (matrixMainOtherCount_adjMatrix H).symm) :=
    funext (coronaMainAugOrderEmb_apply_eq H)
  have hsurj : Function.Surjective
      (Fin.cast (congrArg (· + 1) (matrixMainOtherCount_adjMatrix H).symm)) :=
    (Fin.castOrderIso (congrArg (· + 1) (matrixMainOtherCount_adjMatrix H).symm)).surjective
  change Set.range (coronaMainAugOrderEmb H : Fin (coronaMainOtherCount H + 1) → ℝ) = _
  rw [hcomp, Set.range_comp, hsurj.range_eq, Set.image_univ, range_matrixMainAugOrderEmb,
    matrixMainEigenvalues_adjMatrix H]

theorem coronaMainAugOrderEmb_zero_eq_sInf (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    coronaMainAugOrderEmb H 0 = sInf (H.mainEigenvalues ∪ {-2}) := by
  rw [coronaMainAugOrderEmb_apply_eq H 0]
  change matrixMainAugOrderEmb (H.adjMatrix ℝ) 0 = sInf (H.mainEigenvalues ∪ {-2})
  rw [matrixMainAugOrderEmb_zero_eq_sInf, matrixMainEigenvalues_adjMatrix H]

/-- The pole set $\{-\alpha - 2 \mid \alpha \in \mathrm{ev}_{\mathrm{M}}(A_H) \setminus \{-2\}\}$
of $\omega_H$. -/
noncomputable def coronaOmegaPoles (H : SimpleGraph V₂) : Set ℝ :=
  let _ := Classical.decRel H.Adj
  matrixCoronaOmegaPoles (H.adjMatrix ℝ)

theorem coronaOmegaPoles_def (H : SimpleGraph V₂) :
    coronaOmegaPoles H =
      let _ := Classical.decRel H.Adj
      matrixCoronaOmegaPoles (H.adjMatrix ℝ) := by rfl

@[simp] theorem coronaOmegaPoles_adjMatrix (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    matrixCoronaOmegaPoles (H.adjMatrix ℝ) = coronaOmegaPoles H := by
  unfold coronaOmegaPoles
  convert rfl

theorem coronaOmegaPoles_eq_image (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    coronaOmegaPoles H = (fun α ↦ -α - 2) '' (H.mainEigenvalues \ {-2}) := by
  rw [← coronaOmegaPoles_adjMatrix H, matrixCoronaOmegaPoles_def,
    matrixMainEigenvalues_adjMatrix H]

@[simp, grind =] theorem mem_coronaOmegaPoles_iff (H : SimpleGraph V₂) [DecidableRel H.Adj]
    (lam : ℝ) :
    lam ∈ coronaOmegaPoles H ↔ -lam - 2 ∈ H.mainEigenvalues ∧ lam ≠ 0 := by
  rw [← coronaOmegaPoles_adjMatrix H, mem_matrixCoronaOmegaPoles_iff,
    matrixMainEigenvalues_adjMatrix H]

/-- The rational $\omega$-function $\omega_H$ associated with the adjacency matrix of `H`. -/
noncomputable def coronaOmega (H : SimpleGraph V₂) (lam : ℝ) : ℝ :=
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  matrixCoronaOmega (H.adjMatrix ℝ) lam

theorem coronaOmega_def (H : SimpleGraph V₂) (lam : ℝ) :
    coronaOmega H lam =
      let _ := Classical.decEq V₂
      let _ := Classical.decRel H.Adj
      matrixCoronaOmega (H.adjMatrix ℝ) lam := by rfl

@[simp] theorem coronaOmega_adjMatrix (H : SimpleGraph V₂) [DecidableEq V₂] [DecidableRel H.Adj]
    (lam : ℝ) : matrixCoronaOmega (H.adjMatrix ℝ) lam = coronaOmega H lam := by
  unfold coronaOmega
  convert rfl

/-- The set of real zeros of $\omega_H$ outside `coronaOmegaPoles H`. -/
noncomputable def coronaOmegaZeroSet (H : SimpleGraph V₂) : Set ℝ :=
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  matrixCoronaOmegaZeroSet (H.adjMatrix ℝ)

theorem coronaOmegaZeroSet_def (H : SimpleGraph V₂) :
    coronaOmegaZeroSet H =
      let _ := Classical.decEq V₂
      let _ := Classical.decRel H.Adj
      matrixCoronaOmegaZeroSet (H.adjMatrix ℝ) := by rfl

@[simp] theorem coronaOmegaZeroSet_adjMatrix (H : SimpleGraph V₂) [DecidableEq V₂]
    [DecidableRel H.Adj] : matrixCoronaOmegaZeroSet (H.adjMatrix ℝ) = coronaOmegaZeroSet H := by
  unfold coronaOmegaZeroSet
  convert rfl

@[simp, grind =] theorem mem_coronaOmegaZeroSet_iff (H : SimpleGraph V₂) (lam : ℝ) :
    lam ∈ coronaOmegaZeroSet H ↔ lam ∉ coronaOmegaPoles H ∧ coronaOmega H lam = 0 := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaOmegaZeroSet_adjMatrix H, mem_matrixCoronaOmegaZeroSet_iff,
    coronaOmegaPoles_adjMatrix H, coronaOmega_adjMatrix H]

/-- Descending enumeration $\lambda_1 > \lambda_2 > \dots > \lambda_{k_H}$ of the real zeros of
$\omega_H$, indexed by `Fin (coronaMainOtherCount H)`. -/
noncomputable def coronaOmegaZero (H : SimpleGraph V₂) (i : Fin (coronaMainOtherCount H)) : ℝ :=
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  matrixCoronaOmegaZero (H.adjMatrix ℝ) (Fin.cast (coronaMainOtherCount_def H) i)

theorem coronaOmegaZero_def (H : SimpleGraph V₂) (i : Fin (coronaMainOtherCount H)) :
    coronaOmegaZero H i =
      let _ := Classical.decEq V₂
      let _ := Classical.decRel H.Adj
      matrixCoronaOmegaZero (H.adjMatrix ℝ) (Fin.cast (coronaMainOtherCount_def H) i) := by rfl

/-- The largest real zero $\lambda_* = \sup \mathrm{coronaOmegaZeroSet}(H)$ of $\omega_H$. -/
noncomputable def coronaLambdaStar (H : SimpleGraph V₂) : ℝ :=
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  matrixCoronaLambdaStar (H.adjMatrix ℝ)

theorem coronaLambdaStar_def (H : SimpleGraph V₂) :
    coronaLambdaStar H =
      let _ := Classical.decEq V₂
      let _ := Classical.decRel H.Adj
      matrixCoronaLambdaStar (H.adjMatrix ℝ) := by rfl

@[simp] theorem coronaLambdaStar_adjMatrix (H : SimpleGraph V₂) [DecidableEq V₂]
    [DecidableRel H.Adj] : matrixCoronaLambdaStar (H.adjMatrix ℝ) = coronaLambdaStar H := by
  unfold coronaLambdaStar
  convert rfl

theorem coronaLambdaStar_eq_sSup (H : SimpleGraph V₂) :
    coronaLambdaStar H = sSup (coronaOmegaZeroSet H) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaLambdaStar_adjMatrix H, matrixCoronaLambdaStar_def, coronaOmegaZeroSet_adjMatrix H]

/-- The rational $\psi$-function $\psi_H$ associated with the adjacency matrix of `H`, extending
$\lambda / \omega_H(\lambda)$ analytically across `coronaOmegaPoles H`. -/
noncomputable def coronaPsi (H : SimpleGraph V₂) (lam : ℝ) : ℝ :=
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  matrixCoronaPsi (H.adjMatrix ℝ) lam

theorem coronaPsi_def (H : SimpleGraph V₂) (lam : ℝ) :
    coronaPsi H lam =
      let _ := Classical.decEq V₂
      let _ := Classical.decRel H.Adj
      matrixCoronaPsi (H.adjMatrix ℝ) lam := by rfl

@[simp] theorem coronaPsi_adjMatrix (H : SimpleGraph V₂) [DecidableEq V₂] [DecidableRel H.Adj]
    (lam : ℝ) : matrixCoronaPsi (H.adjMatrix ℝ) lam = coronaPsi H lam := by
  unfold coronaPsi
  convert rfl

@[simp] theorem coronaPsi_zero (H : SimpleGraph V₂) : coronaPsi H 0 = 0 := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaPsi_adjMatrix H, matrixCoronaPsi_zero]

/-- The rightmost branch inverse $\psi_{H*}^{-1} : \mathbb{R} \to (\lambda_*, +\infty)$ of
$\psi_H|_{(\lambda_*, +\infty)}$. -/
noncomputable def coronaPsiInv (H : SimpleGraph V₂) (y : ℝ) : ℝ :=
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  matrixCoronaPsiInv (H.adjMatrix ℝ) y

theorem coronaPsiInv_def (H : SimpleGraph V₂) (y : ℝ) :
    coronaPsiInv H y =
      let _ := Classical.decEq V₂
      let _ := Classical.decRel H.Adj
      matrixCoronaPsiInv (H.adjMatrix ℝ) y := by rfl

@[simp] theorem coronaPsiInv_adjMatrix (H : SimpleGraph V₂) [DecidableEq V₂] [DecidableRel H.Adj]
    (y : ℝ) : matrixCoronaPsiInv (H.adjMatrix ℝ) y = coronaPsiInv H y := by
  unfold coronaPsiInv
  convert rfl

end GraphOmegaPsiDefs

/-! ### 6. Main Eigenvalues and Adjacency Spectrum -/

section GraphMainEigenvalues

variable {V₂ : Type*} [Fintype V₂]

/-- Every finite simple graph has finitely many real adjacency eigenvalues. -/
theorem finite_spectrum_adjMatrix [DecidableEq V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    (spectrum ℝ (H.adjMatrix ℝ)).Finite :=
  finite_spectrum_real (H.adjMatrix ℝ)

/-- Every main eigenvalue of `H` lies in `spectrum ℝ (H.adjMatrix ℝ)`. -/
theorem mainEigenvalues_subset_spectrum_adjMatrix [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : H.mainEigenvalues ⊆ spectrum ℝ (H.adjMatrix ℝ) := by
  rw [← matrixMainEigenvalues_adjMatrix H]
  exact matrixMainEigenvalues_subset_spectrum (H.adjMatrix ℝ)

/-- On a nonempty finite vertex type, `H.mainEigenvalues` is nonempty. -/
theorem nonempty_mainEigenvalues [Nonempty V₂] (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    H.mainEigenvalues.Nonempty :=
  H.nonempty_mainEigenvalues

/-- On a nonempty finite vertex type, `spectrum ℝ (H.adjMatrix ℝ)` is nonempty. -/
theorem nonempty_spectrum_adjMatrix [Nonempty V₂] [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : (spectrum ℝ (H.adjMatrix ℝ)).Nonempty :=
  (nonempty_mainEigenvalues H).mono (mainEigenvalues_subset_spectrum_adjMatrix H)

/-- On a nonempty finite vertex type, `sInf (spectrum ℝ (H.adjMatrix ℝ))` is the least element of
`spectrum ℝ (H.adjMatrix ℝ)`. -/
theorem isLeast_sInf_spectrum_adjMatrix [Nonempty V₂] [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] :
    IsLeast (spectrum ℝ (H.adjMatrix ℝ)) (sInf (spectrum ℝ (H.adjMatrix ℝ))) := by
  have hs := finite_spectrum_adjMatrix H
  have hne := hs.toFinset_nonempty.mpr (nonempty_spectrum_adjMatrix H)
  have hmin : IsLeast (hs.toFinset : Set ℝ) (hs.toFinset.min' hne) :=
    ⟨Finset.min'_mem _ hne, fun x hx ↦ Finset.min'_le _ x (by simpa using hx)⟩
  rw [Set.Finite.coe_toFinset] at hmin
  rwa [← hmin.csInf_eq] at hmin

/-- On a nonempty finite vertex type, `sSup (spectrum ℝ (H.adjMatrix ℝ))` is the greatest element
of `spectrum ℝ (H.adjMatrix ℝ)`. -/
theorem isGreatest_sSup_spectrum_adjMatrix [Nonempty V₂] [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] :
    IsGreatest (spectrum ℝ (H.adjMatrix ℝ)) (sSup (spectrum ℝ (H.adjMatrix ℝ))) := by
  have hs := finite_spectrum_adjMatrix H
  have hne := hs.toFinset_nonempty.mpr (nonempty_spectrum_adjMatrix H)
  have hmax : IsGreatest (hs.toFinset : Set ℝ) (hs.toFinset.max' hne) :=
    ⟨Finset.max'_mem _ hne, fun x hx ↦ Finset.le_max' _ x (by simpa using hx)⟩
  rw [Set.Finite.coe_toFinset] at hmax
  rwa [← hmax.csSup_eq] at hmax

/-- For every simple graph `H` on a nonempty finite vertex type, `-2` cannot be the sole main
eigenvalue of `H.adjMatrix ℝ`: `H.mainEigenvalues ≠ {-2}`. -/
theorem mainEigenvalues_ne_singleton_neg_two [Nonempty V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : H.mainEigenvalues ≠ {-2} := by
  let _ := Classical.decEq V₂
  intro hEq
  let A := H.adjMatrix ℝ
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (H.isSymm_adjMatrix (α := ℝ))
  have hmain : matrixMainEigenvalues A = {-2} := by
    rwa [matrixMainEigenvalues_adjMatrix H]
  have hterm : ∀ α ∈ A.charpoly.roots.toFinset,
      (α + 2) • (A.realSpectralProj α *ᵥ (1 : V₂ → ℝ)) = 0 := fun α _ ↦ by
    by_cases hα : α = -2
    · rw [hα, neg_add_cancel, zero_smul]
    · have hnot : α ∉ matrixMainEigenvalues A := by simp [hmain, hα]
      rw [not_not.mp
        (mt (mem_matrixMainEigenvalues_iff_realSpectralProj_mulVec_one_ne_zero A α).mpr hnot),
        smul_zero]
  have hsum0 : (A + (2 : ℝ) • 1) *ᵥ (1 : V₂ → ℝ) = 0 := by
    calc
      (A + (2 : ℝ) • 1) *ᵥ (1 : V₂ → ℝ)
          = (∑ α ∈ A.charpoly.roots.toFinset, α • A.realSpectralProj α +
              (2 : ℝ) • ∑ α ∈ A.charpoly.roots.toFinset, A.realSpectralProj α) *ᵥ 1 := by
            rw [Matrix.sum_smul_realSpectralProj_eq hH, Matrix.sum_realSpectralProj_eq_one hH]
      _ = ∑ α ∈ A.charpoly.roots.toFinset,
            (α + 2) • (A.realSpectralProj α *ᵥ (1 : V₂ → ℝ)) := by
            rw [Finset.smul_sum, ← Finset.sum_add_distrib, Matrix.sum_mulVec]
            exact Finset.sum_congr rfl fun α _ ↦ by
              rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, add_smul]
      _ = 0 := Finset.sum_eq_zero hterm
  obtain ⟨v₀⟩ := ‹Nonempty V₂›
  have hv₀ : (A *ᵥ (1 : V₂ → ℝ)) v₀ + 2 = 0 := by
    have h := congrFun hsum0 v₀
    rwa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h
  have hnn : 0 ≤ (A *ᵥ (1 : V₂ → ℝ)) v₀ := by
    simp only [A, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun w _ ↦ by
      simp only [adjMatrix_apply]
      split_ifs <;> norm_num
  linarith

/-- Every simple graph `H` on a nonempty finite vertex type has `1 ≤ coronaMainOtherCount H`. -/
theorem one_le_coronaMainOtherCount [Nonempty V₂] (H : SimpleGraph V₂) :
    1 ≤ coronaMainOtherCount H := by
  let _ := Classical.decRel H.Adj
  rw [← matrixMainOtherCount_adjMatrix H,
    one_le_matrixMainOtherCount_iff_ne_singleton (H.isSymm_adjMatrix (α := ℝ)),
    matrixMainEigenvalues_adjMatrix H]
  exact mainEigenvalues_ne_singleton_neg_two H

/-- Every simple graph `H` on a nonempty finite vertex type satisfies
`1 ≤ matrixMainOtherCount (H.adjMatrix ℝ)`. -/
theorem one_le_matrixMainOtherCount_adjMatrix [Nonempty V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] : 1 ≤ matrixMainOtherCount (H.adjMatrix ℝ) := by
  rw [matrixMainOtherCount_adjMatrix H]
  exact one_le_coronaMainOtherCount H

/-- On a nonempty finite vertex type,
`sSup (spectrum ℝ (H.adjMatrix ℝ)) = H.adjSpectralRadius`. -/
theorem sSup_spectrum_adjMatrix_eq_adjSpectralRadius [Nonempty V₂] [DecidableEq V₂]
    (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    sSup (spectrum ℝ (H.adjMatrix ℝ)) = H.adjSpectralRadius := by
  obtain ⟨v, _, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hmem : H.adjSpectralRadius ∈ spectrum ℝ (H.adjMatrix ℝ) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, heig⟩
  refine IsGreatest.csSup_eq ⟨hmem, fun α hα ↦ ?_⟩
  obtain ⟨w, hw0, hAw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hα
  rw [H.adjSpectralRadius_def]
  exact (le_abs_self α).trans (Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hw0 hAw)

/-- Perron–Frobenius main-eigenvalue theorem: on a nonempty finite vertex type, the largest
adjacency eigenvalue `sSup (spectrum ℝ (H.adjMatrix ℝ))` belongs to `H.mainEigenvalues`. -/
theorem sSup_spectrum_adjMatrix_mem_mainEigenvalues [Nonempty V₂] [DecidableEq V₂]
    (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    sSup (spectrum ℝ (H.adjMatrix ℝ)) ∈ H.mainEigenvalues := by
  rw [sSup_spectrum_adjMatrix_eq_adjSpectralRadius H,
    H.mem_mainEigenvalues_iff, H.isMainEigenvalue_iff]
  obtain ⟨v, hv_nn, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
  refine ⟨v, heig, fun hsum ↦ ?_⟩
  have hv0 : v = 0 := funext fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hv_nn j).mp hsum i (Finset.mem_univ i)
  simp [hv0] at hv1

end GraphMainEigenvalues

/-! ### 7. Graph-Level $\omega_H$, $\psi_H$, and Branch Inverse $\psi_{H*}^{-1}$ -/

section GraphOmegaPsiTheory

private lemma adjSymm {V₂ : Type*} (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    (H.adjMatrix ℝ).IsSymm := H.isSymm_adjMatrix (α := ℝ)

variable {V₂ : Type*} [Fintype V₂]

/-- Determinant nonvanishing criterion: `(H.adjMatrix ℝ + (2 + lam) • 1).det ≠ 0` holds if and
only if `-2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ)`. -/
theorem det_adjMatrix_add_two_add_smul_ne_zero_iff [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (lam : ℝ) :
    (H.adjMatrix ℝ + (2 + lam) • 1).det ≠ 0 ↔ -2 - lam ∉ spectrum ℝ (H.adjMatrix ℝ) := by
  rw [det_add_smul_one_ne_zero_iff (H.adjMatrix ℝ) (2 + lam),
    show -(2 + lam) = -2 - lam by ring]

/-- Resolvent representation $\omega_H(\lambda) = 1 + \lambda \langle \mathbf{1},
(A_H + (2 + \lambda) I)^{-1} \mathbf{1} \rangle$ whenever $\det(A_H + (2 + \lambda) I) \neq 0$. -/
theorem coronaOmega_eq_one_add_mul_resolvent [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] {lam : ℝ} (hdet : (H.adjMatrix ℝ + (2 + lam) • 1).det ≠ 0) :
    coronaOmega H lam = 1 + lam * dotProduct 1 ((H.adjMatrix ℝ + (2 + lam) • 1)⁻¹ *ᵥ 1) := by
  rw [← coronaOmega_adjMatrix H]
  exact matrixCoronaOmega_eq_one_add_mul_resolvent (adjSymm H) hdet

/-- Away from `coronaOmegaPoles H`, `coronaOmega H` is real-analytic. -/
theorem analyticAt_coronaOmega (H : SimpleGraph V₂) {lam : ℝ} (hlam : lam ∉ coronaOmegaPoles H) :
    AnalyticAt ℝ (coronaOmega H) lam := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hfun : coronaOmega H = matrixCoronaOmega (H.adjMatrix ℝ) :=
    funext fun x ↦ (coronaOmega_adjMatrix H x).symm
  rw [hfun]
  exact analyticAt_matrixCoronaOmega (H.adjMatrix ℝ) (by rwa [coronaOmegaPoles_adjMatrix H])

/-- The function `coronaOmega H` has exactly `coronaMainOtherCount H` distinct real zeros. -/
theorem ncard_coronaOmegaZeroSet (H : SimpleGraph V₂) :
    (coronaOmegaZeroSet H).ncard = coronaMainOtherCount H := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaOmegaZeroSet_adjMatrix H, ← matrixMainOtherCount_adjMatrix H]
  exact ncard_matrixCoronaOmegaZeroSet (adjSymm H)

/-- The enumerated zeros `coronaOmegaZero H` of $\omega_H$ are strictly decreasing. -/
theorem strictAnti_coronaOmegaZero (H : SimpleGraph V₂) : StrictAnti (coronaOmegaZero H) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  intro i j hij
  exact strictAnti_matrixCoronaOmegaZero (H.adjMatrix ℝ) hij

/-- The enumerated zeros `coronaOmegaZero H` exhaust `coronaOmegaZeroSet H`. -/
theorem coronaOmegaZeroSet_eq_range_coronaOmegaZero (H : SimpleGraph V₂) :
    coronaOmegaZeroSet H = Set.range (coronaOmegaZero H) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaOmegaZeroSet_adjMatrix H, matrixCoronaOmegaZeroSet_eq_range_matrixCoronaOmegaZero
    (adjSymm H)]
  ext lam
  simp only [Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨Fin.cast (coronaMainOtherCount_def H).symm j, hj⟩,
    fun ⟨i, hi⟩ ↦ ⟨Fin.cast (coronaMainOtherCount_def H) i, hi⟩⟩

/-- Strict interlacing $-\alpha_{i+2} - 2 < \lambda_{i+1} < -\alpha_{i+1} - 2$ between the real
zeros of $\omega_H$ and the shifted augmented main eigenvalues of `H`. -/
theorem coronaOmegaZero_mem_Ioo (H : SimpleGraph V₂) (i : Fin (coronaMainOtherCount H)) :
    coronaOmegaZero H i ∈
      Set.Ioo (-coronaMainAugOrderEmb H i.succ - 2)
        (-coronaMainAugOrderEmb H i.castSucc - 2) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  let i' : Fin (matrixMainOtherCount (H.adjMatrix ℝ)) :=
    Fin.cast (matrixMainOtherCount_adjMatrix H).symm i
  have h0 : coronaOmegaZero H i = matrixCoronaOmegaZero (H.adjMatrix ℝ) i' := by
    rw [coronaOmegaZero_def]
  have h1 : coronaMainAugOrderEmb H i.succ =
      matrixMainAugOrderEmb (H.adjMatrix ℝ) i'.succ := by
    rw [coronaMainAugOrderEmb_apply_eq H i.succ]
    congr 1
  have h2 : coronaMainAugOrderEmb H i.castSucc =
      matrixMainAugOrderEmb (H.adjMatrix ℝ) i'.castSucc := by
    rw [coronaMainAugOrderEmb_apply_eq H i.castSucc]
    congr 1
  rw [h0, h1, h2]
  exact matrixCoronaOmegaZero_mem_Ioo (H.adjMatrix ℝ) i'

/-- Away from `coronaOmegaPoles H`, $\psi_H(\lambda) = \lambda / \omega_H(\lambda)$. -/
theorem coronaPsi_eq_div_coronaOmega (H : SimpleGraph V₂) {lam : ℝ}
    (hlam : lam ∉ coronaOmegaPoles H) : coronaPsi H lam = lam / coronaOmega H lam := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaPsi_adjMatrix H, ← coronaOmega_adjMatrix H]
  exact matrixCoronaPsi_eq_div_matrixCoronaOmega (H.adjMatrix ℝ)
    (by rwa [coronaOmegaPoles_adjMatrix H])

/-- Outside `coronaOmegaZeroSet H`, `coronaPsi H` is real-analytic. -/
theorem analyticAt_coronaPsi (H : SimpleGraph V₂) {lam : ℝ}
    (hlam : lam ∉ coronaOmegaZeroSet H) : AnalyticAt ℝ (coronaPsi H) lam := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hfun : coronaPsi H = matrixCoronaPsi (H.adjMatrix ℝ) :=
    funext fun x ↦ (coronaPsi_adjMatrix H x).symm
  rw [hfun]
  exact analyticAt_matrixCoronaPsi (H.adjMatrix ℝ) (by rwa [coronaOmegaZeroSet_adjMatrix H])

section NonemptyFiber

variable [Nonempty V₂]

/-- On a nonempty finite vertex type, `coronaLambdaStar H` is the greatest element of
`coronaOmegaZeroSet H`. -/
theorem isGreatest_coronaOmegaZeroSet_coronaLambdaStar (H : SimpleGraph V₂) :
    IsGreatest (coronaOmegaZeroSet H) (coronaLambdaStar H) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaOmegaZeroSet_adjMatrix H, ← coronaLambdaStar_adjMatrix H]
  exact isGreatest_matrixCoronaOmegaZeroSet_matrixCoronaLambdaStar (adjSymm H)
    (one_le_matrixMainOtherCount_adjMatrix H)

/-- Strict interlacing $-\alpha_2 - 2 < \lambda_* < -\alpha_1 - 2$ for `coronaLambdaStar H`. -/
theorem coronaLambdaStar_mem_Ioo (H : SimpleGraph V₂) :
    coronaLambdaStar H ∈
      Set.Ioo (-coronaMainAugOrderEmb H ⟨1, Nat.succ_lt_succ (one_le_coronaMainOtherCount H)⟩ - 2)
        (-coronaMainAugOrderEmb H 0 - 2) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hk : 1 ≤ matrixMainOtherCount (H.adjMatrix ℝ) :=
    one_le_matrixMainOtherCount_adjMatrix H
  have h1 : coronaMainAugOrderEmb H ⟨1, Nat.succ_lt_succ (one_le_coronaMainOtherCount H)⟩ =
      matrixMainAugOrderEmb (H.adjMatrix ℝ) ⟨1, Nat.succ_lt_succ hk⟩ := by
    rw [coronaMainAugOrderEmb_apply_eq H]
    congr 1
  have h0 : coronaMainAugOrderEmb H 0 = matrixMainAugOrderEmb (H.adjMatrix ℝ) 0 := by
    rw [coronaMainAugOrderEmb_apply_eq H 0]
    congr 1
  rw [← coronaLambdaStar_adjMatrix H, h1, h0]
  exact matrixCoronaLambdaStar_mem_Ioo (adjSymm H) hk

/-- On a nonempty finite vertex type, `coronaPsi H` is strictly increasing on
`(coronaLambdaStar H, +∞)`. -/
theorem strictMonoOn_coronaPsi_Ioi (H : SimpleGraph V₂) :
    StrictMonoOn (coronaPsi H) (Set.Ioi (coronaLambdaStar H)) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hfun : coronaPsi H = matrixCoronaPsi (H.adjMatrix ℝ) :=
    funext fun x ↦ (coronaPsi_adjMatrix H x).symm
  rw [hfun, ← coronaLambdaStar_adjMatrix H]
  exact strictMonoOn_matrixCoronaPsi_Ioi (adjSymm H) (one_le_matrixMainOtherCount_adjMatrix H)

/-- On a nonempty finite vertex type, `coronaPsi H` maps `(coronaLambdaStar H, +∞)` bijectively
onto `ℝ`. -/
theorem bijOn_coronaPsi_Ioi (H : SimpleGraph V₂) :
    Set.BijOn (coronaPsi H) (Set.Ioi (coronaLambdaStar H)) Set.univ := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hfun : coronaPsi H = matrixCoronaPsi (H.adjMatrix ℝ) :=
    funext fun x ↦ (coronaPsi_adjMatrix H x).symm
  rw [hfun, ← coronaLambdaStar_adjMatrix H]
  exact bijOn_matrixCoronaPsi_Ioi (adjSymm H) (one_le_matrixMainOtherCount_adjMatrix H)

/-- On a nonempty finite vertex type, `coronaPsiInv H` is strictly increasing on `ℝ`. -/
theorem strictMono_coronaPsiInv (H : SimpleGraph V₂) : StrictMono (coronaPsiInv H) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hfun : coronaPsiInv H = matrixCoronaPsiInv (H.adjMatrix ℝ) :=
    funext fun x ↦ (coronaPsiInv_adjMatrix H x).symm
  rw [hfun]
  exact strictMono_matrixCoronaPsiInv (adjSymm H) (one_le_matrixMainOtherCount_adjMatrix H)

/-- For every `y : ℝ`, `coronaLambdaStar H < coronaPsiInv H y`. -/
theorem coronaLambdaStar_lt_coronaPsiInv (H : SimpleGraph V₂) (y : ℝ) :
    coronaLambdaStar H < coronaPsiInv H y := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaLambdaStar_adjMatrix H, ← coronaPsiInv_adjMatrix H]
  exact matrixCoronaLambdaStar_lt_matrixCoronaPsiInv (adjSymm H)
    (one_le_matrixMainOtherCount_adjMatrix H) y

/-- For every `y : ℝ`, `coronaPsiInv H y` is not a zero of $\omega_H$. -/
theorem coronaPsiInv_notMem_coronaOmegaZeroSet (H : SimpleGraph V₂) (y : ℝ) :
    coronaPsiInv H y ∉ coronaOmegaZeroSet H :=
  fun hz ↦ not_le_of_gt (coronaLambdaStar_lt_coronaPsiInv H y)
    ((isGreatest_coronaOmegaZeroSet_coronaLambdaStar H).2 hz)

/-- Right-inverse identity `coronaPsi H (coronaPsiInv H y) = y` for all `y : ℝ`. -/
@[simp] theorem coronaPsi_coronaPsiInv (H : SimpleGraph V₂) (y : ℝ) :
    coronaPsi H (coronaPsiInv H y) = y := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaPsi_adjMatrix H, ← coronaPsiInv_adjMatrix H]
  exact matrixCoronaPsi_matrixCoronaPsiInv (adjSymm H)
    (one_le_matrixMainOtherCount_adjMatrix H) y

/-- Left-inverse identity `coronaPsiInv H (coronaPsi H lam) = lam` for
`coronaLambdaStar H < lam`. -/
theorem coronaPsiInv_coronaPsi (H : SimpleGraph V₂) {lam : ℝ} (hlam : coronaLambdaStar H < lam) :
    coronaPsiInv H (coronaPsi H lam) = lam := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  rw [← coronaPsiInv_adjMatrix H, ← coronaPsi_adjMatrix H]
  exact matrixCoronaPsiInv_matrixCoronaPsi (adjSymm H)
    (one_le_matrixMainOtherCount_adjMatrix H) (by rwa [coronaLambdaStar_adjMatrix H])

/-- `coronaPsiInv H` is real-analytic at every `y : ℝ`. -/
theorem analyticAt_coronaPsiInv (H : SimpleGraph V₂) (y : ℝ) :
    AnalyticAt ℝ (coronaPsiInv H) y := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hfun : coronaPsiInv H = matrixCoronaPsiInv (H.adjMatrix ℝ) :=
    funext fun x ↦ (coronaPsiInv_adjMatrix H x).symm
  rw [hfun]
  exact analyticAt_matrixCoronaPsiInv (adjSymm H) (one_le_matrixMainOtherCount_adjMatrix H) y

/-- As `y → -∞`, `coronaPsiInv H y → coronaLambdaStar H`. -/
theorem tendsto_coronaPsiInv_atBot (H : SimpleGraph V₂) :
    Tendsto (coronaPsiInv H) atBot (𝓝 (coronaLambdaStar H)) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hfun : coronaPsiInv H = matrixCoronaPsiInv (H.adjMatrix ℝ) :=
    funext fun x ↦ (coronaPsiInv_adjMatrix H x).symm
  rw [hfun, ← coronaLambdaStar_adjMatrix H]
  exact tendsto_matrixCoronaPsiInv_atBot (adjSymm H) (one_le_matrixMainOtherCount_adjMatrix H)

/-- As `y → +∞`, `coronaPsiInv H y → +∞`. -/
theorem tendsto_coronaPsiInv_atTop (H : SimpleGraph V₂) :
    Tendsto (coronaPsiInv H) atTop atTop := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hfun : coronaPsiInv H = matrixCoronaPsiInv (H.adjMatrix ℝ) :=
    funext fun x ↦ (coronaPsiInv_adjMatrix H x).symm
  rw [hfun]
  exact tendsto_matrixCoronaPsiInv_atTop (adjSymm H) (one_le_matrixMainOtherCount_adjMatrix H)

/-- Evaluation at `0`: `coronaPsiInv H 0 = -sInf (H.mainEigenvalues ∪ {-2}) - 2`. -/
theorem coronaPsiInv_zero (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    coronaPsiInv H 0 = -sInf (H.mainEigenvalues ∪ {-2}) - 2 := by
  let _ := Classical.decEq V₂
  rw [← coronaPsiInv_adjMatrix H, ← matrixMainEigenvalues_adjMatrix H]
  exact matrixCoronaPsiInv_zero_of_nonempty (adjSymm H)

/-- For every `y : ℝ`, `coronaPsiInv H y` is the greatest real solution `lam` to
`coronaPsi H lam = y`. -/
theorem isGreatest_coronaPsi_eq_coronaPsiInv (H : SimpleGraph V₂) (y : ℝ) :
    IsGreatest {lam : ℝ | coronaPsi H lam = y} (coronaPsiInv H y) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hset : {lam : ℝ | coronaPsi H lam = y} =
      {lam : ℝ | matrixCoronaPsi (H.adjMatrix ℝ) lam = y} := by
    ext lam
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, coronaPsi_adjMatrix H]
  rw [hset, ← coronaPsiInv_adjMatrix H]
  exact isGreatest_matrixCoronaPsi_eq_matrixCoronaPsiInv (adjSymm H)
    (one_le_matrixMainOtherCount_adjMatrix H) y

/-- For every `y : ℝ`, `coronaPsiInv H y` is the greatest element of
`{lam : ℝ | lam ∉ coronaOmegaZeroSet H ∧ coronaPsi H lam = y}`. -/
theorem isGreatest_notMem_and_coronaPsi_eq_coronaPsiInv (H : SimpleGraph V₂) (y : ℝ) :
    IsGreatest {lam : ℝ | lam ∉ coronaOmegaZeroSet H ∧ coronaPsi H lam = y}
      (coronaPsiInv H y) := by
  let _ := Classical.decEq V₂
  let _ := Classical.decRel H.Adj
  have hset : {lam : ℝ | lam ∉ coronaOmegaZeroSet H ∧ coronaPsi H lam = y} =
      {lam : ℝ | lam ∉ matrixCoronaOmegaZeroSet (H.adjMatrix ℝ) ∧
        matrixCoronaPsi (H.adjMatrix ℝ) lam = y} := by
    ext lam
    simp only [Set.mem_ofPred_eq, coronaOmegaZeroSet_adjMatrix H, coronaPsi_adjMatrix H]
  rw [hset, ← coronaPsiInv_adjMatrix H]
  exact isGreatest_notMem_and_matrixCoronaPsi_eq_matrixCoronaPsiInv (adjSymm H)
    (one_le_matrixMainOtherCount_adjMatrix H) y

/-- Supremum formula `coronaPsiInv H y = sSup {lam : ℝ | coronaPsi H lam = y}` for every
`y : ℝ`. -/
theorem coronaPsiInv_eq_sSup (H : SimpleGraph V₂) (y : ℝ) :
    coronaPsiInv H y = sSup {lam : ℝ | coronaPsi H lam = y} :=
  (isGreatest_coronaPsi_eq_coronaPsiInv H y).csSup_eq.symm

end NonemptyFiber

/-- Concrete non-vacuity witness on `K_{2,2} ⊙ K_V`: for any nonempty finite vertex type `V`,
`((completeBipartiteGraph (Fin 2) (Fin 2)).corona (completeGraph V)).qec = 0`. -/
theorem qec_corona_completeBipartiteGraph_two_two_completeGraph {V : Type*} [Fintype V]
    [Nonempty V] :
    ((completeBipartiteGraph (Fin 2) (Fin 2)).corona (completeGraph V)).qec = 0 := by
  have hconn : (completeBipartiteGraph (Fin 2) (Fin 2)).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hr : ∀ z : Fin 2 ⊕ Fin 2,
        (completeBipartiteGraph (Fin 2) (Fin 2)).Reachable (Sum.inl 0) z := by
      rintro (i | j)
      · fin_cases i
        · exact Reachable.rfl
        · exact (Walk.cons (Or.inl ⟨rfl, rfl⟩ :
            (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (Sum.inl 0) (Sum.inr 0))
            (Walk.cons (Or.inr ⟨rfl, rfl⟩) .nil)).reachable
      · exact SimpleGraph.Adj.reachable (G := completeBipartiteGraph (Fin 2) (Fin 2))
          (Or.inl ⟨rfl, rfl⟩)
    exact (hr x).symm.trans (hr y)
  have hcone_iso : (completeGraph Unit).join (completeGraph V) ≃g completeGraph (Unit ⊕ V) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by rintro (⟨⟩ | x) (⟨⟩ | y) <;> simp }
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nontrivial (Unit ⊕ V) := ⟨⟨Sum.inl (), Sum.inr v₀, Sum.inl_ne_inr⟩⟩
  have hcone_qec : ((completeGraph Unit).join (completeGraph V)).qec ≤ 0 := by
    rw [hcone_iso.qec_eq, qec_completeGraph]
    norm_num
  exact connected_qec_corona_eq_zero_of_left hconn qec_completeBipartiteGraph_two_two hcone_qec

end GraphOmegaPsiTheory

end Papers.arxiv_2512_17258
