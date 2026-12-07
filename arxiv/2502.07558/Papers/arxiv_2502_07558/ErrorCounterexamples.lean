module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2502_07558.ErrorPropagation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Witnesses and Counterexamples for Eq. (4.16) and Theorem 4.5 (Section 4.4)

Concrete non-vacuity witness and statement counterexamples for Eq. `(4.16)` (`\label{eq:err1}`,
`ex_article.tex`, lines 520–526) and Theorem 4.5 (`\label{thm:error}`, `ex_article.tex`, lines
543–571) of `arXiv:2502.07558v2` (Savostianov, Schaub, Guglielmi, Tudisco, *Efficient
Sparsification of Simplicial Complexes via Local Densities of States*) under standard Lean axioms:

1. **3-cycle witness complex (`triangleCycleComplex`)**: 3 vertices, 3 edges, unit weights, exact
   projection identity `H * H = H` for `H = kidScaledOperator (L_1^↓) 3`, `weightedGER = 2 / 3`,
   `gerSamplingProb = 1 / 3`, `β_0 = 1`, and satisfaction of the density hypothesis
   `m_{-1} + β_0 ≤ m_0 / 2`.
2. **Non-vacuity of repaired Theorem 4.5 (`triangleCycleComplex_thm_error_witness`)**: joint
   inhabitation of all hypotheses of `thm_error_gerRamp_fixed_denom` over a canonical Rademacher
   product space.
3. **Deterministic vs expectation counterexample (`counterexample_thm_error_deterministic`)**:
   omitting `𝔼` in Theorem 4.5 fails on `triangleCycleComplex` for every `0 < δ < 1`, `M ≥ 1`, and
   `N_z ≥ 1` on a valid `±1` Rademacher sign matrix in `ker H`.
4. **Factor `8` vs `64` in `N_z` (`thm_error_nz_iff_sixty_four`,
   `counterexample_thm_error_factor_eight`)**: necessary and sufficient equivalence for the proof's
   variance step and concrete `triangleCycleComplex` witness showing the `8` threshold violates it.
5. **Naive self-normalization counterexample (`counterexample_thm_error_self_normalization`)**:
   entrywise `|r̂ - r| ≤ (δ / m_{k+1}) ‖r‖₁` does not imply `|r̂ / ‖r̂‖₁ - p| ≤ δ / m_{k+1}`.
6. **Eq. `(4.16)` sup-inside-expectation counterexample
   (`counterexample_eq_err1_sup_inside_expectation`)**: on a `4 × 4` normalized Walsh–Hadamard
   eigenbasis (`0 ≤ H ≤ 1`) with smooth bump kernel
   `K(u) = expNegInvGlue (1 - 100 * u ^ 2) * Real.exp 1` (`ContDiff ℝ (⊤ : ℕ∞) K`, `K_∞ = 1`,
   `Lip(h^{(0)}) ≤ 30`), `N_z = 1`, `Δh = 1`, `M = 1000000`, every sign vector realizes
   `max_r |ĥ_M^{(0)}(λ_r) - h^{(0)}(λ_r)| ≥ 0.74 > 6 L / M + 2 / π` over every Rademacher space.
   (The companion Theorem 4.5 inside-expectation supremum counterexample
   `counterexample_thm_error_sup_inside_expectation` lives in `SupCounterexamples.lean`.)

## Main declarations

- `Papers.«arxiv-2502.07558».triangleCycleComplex`,
  `Papers.«arxiv-2502.07558».faceCount_triangleCycleComplex_zero`,
  `Papers.«arxiv-2502.07558».faceCount_triangleCycleComplex_one`,
  `Papers.«arxiv-2502.07558».triangleCycleComplex_thm_error_witness`
- `Papers.«arxiv-2502.07558».counterexample_thm_error_deterministic`,
  `Papers.«arxiv-2502.07558».thm_error_nz_iff_sixty_four`,
  `Papers.«arxiv-2502.07558».counterexample_thm_error_factor_eight`,
  `Papers.«arxiv-2502.07558».counterexample_thm_error_self_normalization`
- `Papers.«arxiv-2502.07558».counterexample_eq_err1_sup_inside_expectation`

## Source correspondence

- `ex_article.tex`: Section 4.4 (`ex_article.tex`, lines
  520–526 Eq. `(4.16)` `\label{eq:err1}`, and lines 543–571 Theorem 4.5 `\label{thm:error}`).
-/

public section

noncomputable section

open Finset Matrix MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2502_07558

attribute [local instance] instFintypeRealizationCell

/-! ### 1. Three-Cycle Complex `C_3` and Exact Spectral Properties -/

section TriangleCycleWitness

/-- Face set of the 3-vertex cycle complex `C_3` (`3` vertices, `3` edges, no `2`-simplices). -/
def triangleCycleFaces : Finset (Finset (Fin 3)) :=
  { {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2} }

/-- Three-vertex cycle simplicial complex `C_3` on `Fin 3`. -/
def triangleCycleComplex : AbstractSimplicialComplex (Fin 3) where
  faces := triangleCycleFaces
  isRelLowerSet_faces := by
    have h1 : ∀ σ ∈ triangleCycleFaces, σ.Nonempty := by decide
    have h2 : ∀ σ ∈ triangleCycleFaces, ∀ τ ∈ σ.powerset, τ.Nonempty → τ ∈ triangleCycleFaces := by
      decide
    intro σ hσ
    exact ⟨h1 σ hσ, fun τ hτσ hne ↦ h2 σ hσ τ (Finset.mem_powerset.mpr hτσ) hne⟩
  singleton_mem := by
    have h : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ∈ triangleCycleFaces := by decide
    exact h

/-- Membership characterization for `triangleCycleComplex`. -/
theorem mem_triangleCycleComplex_iff (σ : Finset (Fin 3)) :
    σ ∈ triangleCycleComplex ↔ σ ∈ triangleCycleFaces := by rfl

private def triVert (i : Fin 3) : triangleCycleComplex.RealizationCell 0 :=
  match i with
  | 0 => ⟨⟨({0} : Finset (Fin 3)), by change _ ∈ triangleCycleFaces; decide⟩, by decide⟩
  | 1 => ⟨⟨({1} : Finset (Fin 3)), by change _ ∈ triangleCycleFaces; decide⟩, by decide⟩
  | 2 => ⟨⟨({2} : Finset (Fin 3)), by change _ ∈ triangleCycleFaces; decide⟩, by decide⟩

private def triEdge (j : Fin 3) : triangleCycleComplex.RealizationCell 1 :=
  match j with
  | 0 => ⟨⟨({0, 1} : Finset (Fin 3)), by change _ ∈ triangleCycleFaces; decide⟩, by decide⟩
  | 1 => ⟨⟨({0, 2} : Finset (Fin 3)), by change _ ∈ triangleCycleFaces; decide⟩, by decide⟩
  | 2 => ⟨⟨({1, 2} : Finset (Fin 3)), by change _ ∈ triangleCycleFaces; decide⟩, by decide⟩

private lemma triVert_injective : Function.Injective triVert := fun a b h ↦ by
  have hval := congrArg (fun c : triangleCycleComplex.RealizationCell 0 ↦ c.1.1) h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hval (by decide)

private lemma triVert_surjective : Function.Surjective triVert := fun c ↦ by
  have hc : c.1.1 ∈ triangleCycleFaces := c.1.2
  have hcard : c.1.1.card = 1 := c.2
  rcases Finset.mem_insert.mp hc with h | hc
  · exact ⟨0, AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  rcases Finset.mem_insert.mp hc with h | hc
  · exact ⟨1, AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  rcases Finset.mem_insert.mp hc with h | hc
  · exact ⟨2, AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  · exfalso
    rcases Finset.mem_insert.mp hc with h | hc
    · rw [h] at hcard; revert hcard; decide
    rcases Finset.mem_insert.mp hc with h | h
    · rw [h] at hcard; revert hcard; decide
    · rw [Finset.mem_singleton.mp h] at hcard; revert hcard; decide

private lemma triEdge_injective : Function.Injective triEdge := fun a b h ↦ by
  have hval := congrArg (fun c : triangleCycleComplex.RealizationCell 1 ↦ c.1.1) h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hval (by decide)

private lemma triEdge_surjective : Function.Surjective triEdge := fun c ↦ by
  have hc : c.1.1 ∈ triangleCycleFaces := c.1.2
  have hcard : c.1.1.card = 2 := c.2
  rcases Finset.mem_insert.mp hc with h | hc
  · exfalso; rw [h] at hcard; revert hcard; decide
  rcases Finset.mem_insert.mp hc with h | hc
  · exfalso; rw [h] at hcard; revert hcard; decide
  rcases Finset.mem_insert.mp hc with h | hc
  · exfalso; rw [h] at hcard; revert hcard; decide
  rcases Finset.mem_insert.mp hc with h | hc
  · exact ⟨0, AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  rcases Finset.mem_insert.mp hc with h | h
  · exact ⟨1, AbstractSimplicialComplex.RealizationCell.ext h.symm⟩
  · exact ⟨2, AbstractSimplicialComplex.RealizationCell.ext (Finset.mem_singleton.mp h).symm⟩

private def triVertEquiv : Fin 3 ≃ triangleCycleComplex.RealizationCell 0 :=
  Equiv.ofBijective triVert ⟨triVert_injective, triVert_surjective⟩

private def triEdgeEquiv : Fin 3 ≃ triangleCycleComplex.RealizationCell 1 :=
  Equiv.ofBijective triEdge ⟨triEdge_injective, triEdge_surjective⟩

/-- Vertex count of `triangleCycleComplex` is `3`. -/
theorem faceCount_triangleCycleComplex_zero : triangleCycleComplex.faceCount 0 = 3 := by
  rw [← card_realizationCell_eq_faceCount, ← Fintype.card_congr triVertEquiv, Fintype.card_fin]

/-- Edge count of `triangleCycleComplex` is `3`. -/
theorem faceCount_triangleCycleComplex_one : triangleCycleComplex.faceCount 1 = 3 := by
  rw [← card_realizationCell_eq_faceCount, ← Fintype.card_congr triEdgeEquiv, Fintype.card_fin]

private lemma triEdge_vertices (j : Fin 3) {a b : Fin 3}
    (hj : (triEdge j).1.1 = ({a, b} : Finset (Fin 3))) (hab : a < b) :
    (triEdge j).vertexEmbedding 0 = a ∧ (triEdge j).vertexEmbedding 1 = b := by
  have hm0 : (triEdge j).vertexEmbedding 0 ∈ ({a, b} : Finset (Fin 3)) :=
    hj ▸ (triEdge j).vertexEmbedding_mem 0
  have hm1 : (triEdge j).vertexEmbedding 1 ∈ ({a, b} : Finset (Fin 3)) :=
    hj ▸ (triEdge j).vertexEmbedding_mem 1
  have hlt : ((triEdge j).vertexEmbedding 0 : ℕ) < (triEdge j).vertexEmbedding 1 :=
    (triEdge j).strictMono_vertexEmbedding (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm0 hm1
  have hlt' : (a : ℕ) < (b : ℕ) := hab
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma boundaryMatrix_triangleCycle (i j : Fin 3) :
    boundaryMatrix triangleCycleComplex 0 (triVert i) (triEdge j) =
      match j, i with
      | 0, 0 => -1 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => -1 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 0  | 2, 1 => -1 | 2, 2 => 1 := by
  have hface_eq (k : Fin 3) (r : Fin 2) {v : Fin 3} (hv : (triEdge k).vertexEmbedding r = v)
      (m : Fin 3) (hm : (triEdge k).1.1.erase v = (triVert m).1.1) :
      (triEdge k).face r = triVert m := by
    apply AbstractSimplicialComplex.RealizationCell.ext
    rw [AbstractSimplicialComplex.RealizationCell.face_val, hv, hm]
  have hf :
      ((triEdge 0).face 0 = triVert 1 ∧ (triEdge 0).face 1 = triVert 0) ∧
      ((triEdge 1).face 0 = triVert 2 ∧ (triEdge 1).face 1 = triVert 0) ∧
      ((triEdge 2).face 0 = triVert 2 ∧ (triEdge 2).face 1 = triVert 1) := by
    obtain ⟨h00, h01⟩ := triEdge_vertices 0 rfl (by decide)
    obtain ⟨h10, h11⟩ := triEdge_vertices 1 rfl (by decide)
    obtain ⟨h20, h21⟩ := triEdge_vertices 2 rfl (by decide)
    exact ⟨⟨hface_eq 0 0 h00 1 (by decide), hface_eq 0 1 h01 0 (by decide)⟩,
      ⟨hface_eq 1 0 h10 2 (by decide), hface_eq 1 1 h11 0 (by decide)⟩,
      ⟨hface_eq 2 0 h20 2 (by decide), hface_eq 2 1 h21 1 (by decide)⟩⟩
  simp only [boundaryMatrix_apply, TauCeti.OrderedSimplicialChain.boundary_single,
    Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_two]
  rcases j with ⟨_ | _ | _ | j, hj⟩
  · rw [show (⟨0, hj⟩ : Fin 3) = 0 from rfl, hf.1.1, hf.1.2]
    fin_cases i <;> simp [triVert_injective.eq_iff]
  · rw [show (⟨1, hj⟩ : Fin 3) = 1 from rfl, hf.2.1.1, hf.2.1.2]
    fin_cases i <;> simp [triVert_injective.eq_iff]
  · rw [show (⟨2, hj⟩ : Fin 3) = 2 from rfl, hf.2.2.1, hf.2.2.2]
    fin_cases i <;> simp [triVert_injective.eq_iff]
  · omega

private lemma tri_downLaplacian_apply (a b : Fin 3) :
    weightedDownLaplacian triangleCycleComplex triangleCycleComplex.unitSimplicialWeight 1
        (triEdge a) (triEdge b) =
      if a = b then 2 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
        (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else -1 := by
  have hW : ∀ m : ℕ, weightDiagMatrix triangleCycleComplex
      triangleCycleComplex.unitSimplicialWeight m = 1 := fun m ↦ by
    rw [weightDiagMatrix_def]; convert Matrix.diagonal_one with τ; simp
  rw [weightedDownLaplacian_succ, weightedBoundaryMatrix_def, hW 0, hW 1, inv_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_apply,
    ← Fintype.sum_equiv triVertEquiv _ _ fun _ ↦ rfl, Fin.sum_univ_three]
  change (boundaryMatrix triangleCycleComplex 0 (triVert 0) (triEdge a)) *
      (boundaryMatrix triangleCycleComplex 0 (triVert 0) (triEdge b)) +
    (boundaryMatrix triangleCycleComplex 0 (triVert 1) (triEdge a)) *
      (boundaryMatrix triangleCycleComplex 0 (triVert 1) (triEdge b)) +
    (boundaryMatrix triangleCycleComplex 0 (triVert 2) (triEdge a)) *
      (boundaryMatrix triangleCycleComplex 0 (triVert 2) (triEdge b)) = _
  simp only [boundaryMatrix_triangleCycle]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma tri_scaled_idemp :
    let w := triangleCycleComplex.unitSimplicialWeight
    let H := kidScaledOperator (weightedDownLaplacian triangleCycleComplex w 1) 3
    H * H = H := by
  intro w H
  ext σ₁ σ₂
  obtain ⟨a, rfl⟩ := triEdge_surjective σ₁
  obtain ⟨b, rfl⟩ := triEdge_surjective σ₂
  rw [Matrix.mul_apply, ← Fintype.sum_equiv triEdgeEquiv _ _ fun _ ↦ rfl, Fin.sum_univ_three]
  change H (triEdge a) (triEdge 0) * H (triEdge 0) (triEdge b) +
      H (triEdge a) (triEdge 1) * H (triEdge 1) (triEdge b) +
      H (triEdge a) (triEdge 2) * H (triEdge 2) (triEdge b) = H (triEdge a) (triEdge b)
  simp only [H, w, kidScaledOperator_def, Matrix.smul_apply, smul_eq_mul, tri_downLaplacian_apply]
  fin_cases a <;> fin_cases b <;> norm_num

private lemma tri_scaled_le_one :
    let w := triangleCycleComplex.unitSimplicialWeight
    kidScaledOperator (weightedDownLaplacian triangleCycleComplex w 1) 3 ≤ 1 := by
  intro w
  set H := kidScaledOperator (weightedDownLaplacian triangleCycleComplex w 1) 3
  have hH_symm : Hᵀ = H := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_kidScaledOperator_down triangleCycleComplex w 0 (by norm_num)).isHermitian
  have hid : (1 - H)ᴴ * (1 - H) = 1 - H := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      hH_symm]
    calc (1 - H) * (1 - H) = 1 - H - H + H * H := by noncomm_ring
      _ = 1 - H := by rw [tri_scaled_idemp]; abel
  rw [Matrix.le_iff, ← hid]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - H)

private lemma tri_scaled_gap (i : triangleCycleComplex.RealizationCell 1) :
    let w := triangleCycleComplex.unitSimplicialWeight
    (posSemidef_kidScaledOperator_down triangleCycleComplex w 0 (lamMax := 3)
      (by norm_num)).isHermitian.eigenvalues i ≠ 0 →
    (1 : ℝ) ≤
      (posSemidef_kidScaledOperator_down triangleCycleComplex w 0 (lamMax := 3)
        (by norm_num)).isHermitian.eigenvalues i := by
  intro w hne
  set H := kidScaledOperator (weightedDownLaplacian triangleCycleComplex w 1) 3
  have hH_psd := posSemidef_kidScaledOperator_down triangleCycleComplex w 0 (lamMax := 3)
    (by norm_num)
  have hH := hH_psd.isHermitian
  set U : Matrix (triangleCycleComplex.RealizationCell 1)
    (triangleCycleComplex.RealizationCell 1) ℝ := ↑hH.eigenvectorUnitary
  set lam : triangleCycleComplex.RealizationCell 1 → ℝ := hH.eigenvalues
  set x : triangleCycleComplex.RealizationCell 1 → ℝ := fun j ↦ U j i
  have hUtU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hx_norm : x ⬝ᵥ x = 1 := by
    simpa [x, dotProduct, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, conj_trivial]
      using congrFun (congrFun hUtU i) i
  have hH_cfc : H = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    rw [← cfc_id ℝ H, hH.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]; rfl
  have hUt_x : star U *ᵥ x = Pi.single i 1 := by
    ext k; simpa [x, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (congrFun hUtU k) i
  have hHx : H *ᵥ x = lam i • x := by
    rw [hH_cfc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUt_x]
    ext j; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, x, mul_comm]
  have hsq : (lam i ^ 2) • x = lam i • x := by
    calc (lam i ^ 2) • x = lam i • (lam i • x) := by rw [smul_smul]; ring_nf
      _ = lam i • (H *ᵥ x) := by rw [← hHx]
      _ = H *ᵥ (lam i • x) := (Matrix.mulVec_smul H (lam i) x).symm
      _ = H *ᵥ (H *ᵥ x) := by rw [← hHx]
      _ = (H * H) *ᵥ x := Matrix.mulVec_mulVec x H H
      _ = lam i • x := by rw [tri_scaled_idemp, hHx]
  have hlam_sq : lam i ^ 2 = lam i := by
    have hdot := congrArg (fun v ↦ x ⬝ᵥ v) hsq
    simpa [dotProduct_smul, smul_eq_mul, hx_norm] using hdot
  have h01 : lam i = 0 ∨ lam i = 1 := by
    have : lam i * (lam i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · exact absurd h0 hne
  · exact h1.ge

private lemma eq_zero_of_transpose_mul_eq_zero {m n : Type*} [Fintype m]
    {X : Matrix m n ℝ} (hX : Xᵀ * X = 0) : X = 0 := by
  ext r c
  have hdiag : (Xᵀ * X) c c = 0 := by rw [hX, Matrix.zero_apply]
  rw [Matrix.mul_apply] at hdiag
  simp only [Matrix.transpose_apply] at hdiag
  by_contra hrc
  have hpos : 0 < ∑ i : m, X i c * X i c :=
    Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hrc⟩
  linarith

private lemma tri_moorePenrose_eq :
    let w := triangleCycleComplex.unitSimplicialWeight
    let B := weightedBoundaryMatrix triangleCycleComplex w 0
    B.pinv = (1 / 3 : ℝ) • Bᵀ := by
  intro w B
  set H := kidScaledOperator (weightedDownLaplacian triangleCycleComplex w 1) 3
  have hH_eq : H = (1 / 3 : ℝ) • (Bᵀ * B) := by
    simp only [H, B, kidScaledOperator_def, weightedDownLaplacian_succ]; norm_num
  have hH_symm : Hᵀ = H := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_kidScaledOperator_down triangleCycleComplex w 0 (by norm_num)).isHermitian
  have hHH : H * H = H := tri_scaled_idemp
  have hBB_eq : Bᵀ * B = (3 : ℝ) • H := by
    rw [hH_eq, smul_smul]; norm_num
  have hBH_zero : (B * H - B)ᵀ * (B * H - B) = 0 := by
    have h1 : (B * H - B)ᵀ * (B * H - B) =
        Hᵀ * (Bᵀ * B) * H - Hᵀ * (Bᵀ * B) - (Bᵀ * B) * H + Bᵀ * B := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      abel
    rw [h1, hH_symm, hBB_eq]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hHH]
    abel
  have hBH : B * H = B := sub_eq_zero.mp (eq_zero_of_transpose_mul_eq_zero hBH_zero)
  have hHBt : H * Bᵀ = Bᵀ := by
    calc H * Bᵀ = Hᵀ * Bᵀ := by rw [hH_symm]
      _ = (B * H)ᵀ := (Matrix.transpose_mul B H).symm
      _ = Bᵀ := by rw [hBH]
  symm; refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc B Bᵀ B, ← Matrix.mul_smul,
      ← hH_eq, hBH]
  · calc ((1 / 3 : ℝ) • Bᵀ) * B * ((1 / 3 : ℝ) • Bᵀ)
        = ((1 / 3 : ℝ) • (Bᵀ * B)) * ((1 / 3 : ℝ) • Bᵀ) := by rw [Matrix.smul_mul]
      _ = H * ((1 / 3 : ℝ) • Bᵀ) := by rw [← hH_eq]
      _ = (1 / 3 : ℝ) • (H * Bᵀ) := by rw [Matrix.mul_smul]
      _ = (1 / 3 : ℝ) • Bᵀ := by rw [hHBt]
  · change (B * ((1 / 3 : ℝ) • Bᵀ))ᴴ = B * ((1 / 3 : ℝ) • Bᵀ)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · change (((1 / 3 : ℝ) • Bᵀ) * B)ᴴ = ((1 / 3 : ℝ) • Bᵀ) * B
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_mul, ← hH_eq, hH_symm]

private lemma tri_ger_vals :
    let w := triangleCycleComplex.unitSimplicialWeight
    (∀ σ, weightedGER triangleCycleComplex w 0 σ = 2 / 3) ∧
      (∑ σ : triangleCycleComplex.RealizationCell 1, weightedGER triangleCycleComplex w 0 σ = 2) ∧
      (∀ σ, gerSamplingProb triangleCycleComplex w 0 σ = 1 / 3) ∧
      triangleCycleComplex.bettiNumber ℝ 0 = 1 := by
  intro w
  have hw : triangleCycleComplex.IsPositiveSimplicialWeight w :=
    triangleCycleComplex.isPositiveSimplicialWeight_iff.mpr
      triangleCycleComplex.isPositiveSimplicialWeight_unitSimplicialWeight
  have hger : ∀ σ, weightedGER triangleCycleComplex w 0 σ = 2 / 3 := fun σ ↦ by
    obtain ⟨a, rfl⟩ := triEdge_surjective σ
    rw [weightedGER_def, weightedUpLaplacian_def, transpose_mul_pinv_mul_self_mul,
      tri_moorePenrose_eq, Matrix.smul_mul, ← weightedDownLaplacian_succ, Matrix.smul_apply,
      smul_eq_mul, tri_downLaplacian_apply]
    norm_num
  have hsum :
      ∑ σ : triangleCycleComplex.RealizationCell 1, weightedGER triangleCycleComplex w 0 σ = 2 := by
    simp_rw [hger, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_realizationCell_eq_faceCount, faceCount_triangleCycleComplex_one]; norm_num
  have hprob : ∀ σ, gerSamplingProb triangleCycleComplex w 0 σ = 1 / 3 := fun σ ↦ by
    rw [gerSamplingProb_def, hger, hsum]; norm_num
  have hbetti : triangleCycleComplex.bettiNumber ℝ 0 = 1 := by
    have halt := sum_weightedGER_eq_alternating_range triangleCycleComplex hw 0
    rw [hsum, Finset.sum_range_one, Nat.sub_zero, pow_zero, one_mul,
      faceCount_triangleCycleComplex_zero] at halt
    push_cast at halt
    exact_mod_cast (by linarith : (triangleCycleComplex.bettiNumber ℝ 0 : ℝ) = 1)
  exact ⟨hger, hsum, hprob, hbetti⟩

end TriangleCycleWitness

/-! ### 2. Non-Vacuity Witness and Statement Counterexamples for Theorem 4.5 -/

section Theorem45WitnessAndCounterexamples

/-- **Non-vacuity witness for repaired Theorem 4.5 (`thm_error_gerRamp_fixed_denom`)**: on the
3-cycle `triangleCycleComplex` (`k = 0`, unit weights, `lamMax = 3`, `δ_gap = 1`, `δ = 1 / 2`,
`M = 400`, `N_z = 400`), every hypothesis of `thm_error_gerRamp_fixed_denom` is jointly inhabited
over the canonical Rademacher product space and yields `𝔼[|p̂_σ - p_σ|] ≤ (1 / 2) / 3`. -/
theorem triangleCycleComplex_thm_error_witness :
    let K := triangleCycleComplex
    let w := K.unitSimplicialWeight
    let H := kidScaledOperator (weightedDownLaplacian K w 1) 3
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Z : Ω → Matrix (K.RealizationCell 1) (Fin 400) ℝ),
      K.IsPositiveSimplicialWeight w ∧
      signedSimplexCount K ((0 : ℕ) - 1 : ℤ) + (K.bettiNumber ℝ 0 : ℝ) ≤
        (K.faceCount 0 : ℝ) / 2 ∧
      weightedDownLaplacian K w 1 ≤ (3 : ℝ) • 1 ∧
      (∀ i,
        (posSemidef_kidScaledOperator_down K w 0 (lamMax := 3)
          (by norm_num)).isHermitian.eigenvalues i ≠ 0 →
        (1 : ℝ) ≤
          (posSemidef_kidScaledOperator_down K w 0 (lamMax := 3)
            (by norm_num)).isHermitian.eigenvalues i) ∧
      IsProbabilityMeasure P ∧
      iIndepFun (fun p : K.RealizationCell 1 × Fin 400 ↦ fun ω ↦ Z ω p.1 p.2) P ∧
      (∀ j s, Measurable fun ω ↦ Z ω j s) ∧
      (∀ j s, ∫ ω, Z ω j s ∂P = 0) ∧
      (∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) ∧
      ∀ σ : K.RealizationCell 1,
        let pHat := fun ω ↦ kidKPMDiagEst (gerRamp 1) 400 400 H (Z ω) σ /
          ∑ τ : K.RealizationCell 1, weightedGER K w 0 τ
        ∫ ω, |pHat ω - gerSamplingProb K w 0 σ| ∂P ≤ (1 / 2 : ℝ) / (K.faceCount 1 : ℝ) := by
  intro K w H
  have hw : K.IsPositiveSimplicialWeight w :=
    K.isPositiveSimplicialWeight_iff.mpr K.isPositiveSimplicialWeight_unitSimplicialWeight
  have hdense : signedSimplexCount K ((0 : ℕ) - 1 : ℤ) + (K.bettiNumber ℝ 0 : ℝ) ≤
      (K.faceCount 0 : ℝ) / 2 := by
    rw [show ((0 : ℕ) - 1 : ℤ) = (-1 : ℤ) by rfl, signedSimplexCount_neg_one, zero_add,
      tri_ger_vals.2.2.2, faceCount_triangleCycleComplex_zero]; norm_num
  have hle : weightedDownLaplacian K w 1 ≤ (3 : ℝ) • 1 := by
    have hsm := smul_le_smul_of_nonneg_left tri_scaled_le_one (by norm_num : (0 : ℝ) ≤ 3)
    simpa only [kidScaledOperator_def, smul_smul, show (3 : ℝ) * (3 : ℝ)⁻¹ = 1 by norm_num,
      one_smul] using hsm
  have hgap := tri_scaled_gap
  have hm0 : 0 < K.faceCount 0 := by rw [faceCount_triangleCycleComplex_zero]; omega
  have hm1 : 0 < K.faceCount 1 := by rw [faceCount_triangleCycleComplex_one]; omega
  have hM : 24 * (1 / (1 : ℝ)) *
      ((K.faceCount 1 : ℝ) / ((1 / 2 : ℝ) * (K.faceCount 0 : ℝ))) ≤ (400 : ℕ) := by
    rw [faceCount_triangleCycleComplex_zero, faceCount_triangleCycleComplex_one]; norm_num
  have hNz : (64 / Real.pi ^ 2) *
      ((K.faceCount 1 : ℝ) ^ 2 / ((1 / 2 : ℝ) ^ 2 * (K.faceCount 0 : ℝ) ^ 2)) ≤
      (400 : ℕ) := by
    rw [faceCount_triangleCycleComplex_zero, faceCount_triangleCycleComplex_one]
    have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hdiv : 64 / Real.pi ^ 2 ≤ 64 / 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_sq
    norm_num at *; nlinarith
  obtain ⟨Ω, _, P, Z, hP, hindep, hmeas, hmean, hrad⟩ :=
    exists_rademacher_matrix_space (n := K.RealizationCell 1) 400
  refine ⟨Ω, inferInstance, P, Z, hw, hdense, hle, hgap, hP, hindep, hmeas, hmean, hrad, fun σ ↦
    thm_error_gerRamp_fixed_denom K w hw 0 hdense hm0 hm1 (by norm_num) hle (by norm_num) hgap σ
      (by norm_num) (by omega) hM (by omega) hNz hindep hmeas hmean hrad⟩

private lemma korovkinChebyshevPoly_eval_zero_of_odd {g : ℝ → ℝ}
    (hg_odd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, g (-x) = -g x) (M : ℕ) :
    (korovkinChebyshevPoly M g).eval 0 = 0 := by
  rw [korovkinChebyshevPoly_def, chebyshevCoeff_even_eq_zero_of_odd hg_odd Even.zero,
    Polynomial.eval_add, Polynomial.eval_C, mul_zero, zero_add]
  have hms := map_sum (Polynomial.evalRingHom (0 : ℝ))
    (fun m : ℕ ↦ Polynomial.C (korovkinCoeff M m * chebyshevCoeff g m) *
      Polynomial.Chebyshev.T ℝ m) (Finset.Icc 1 M)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] at hms
  rw [hms]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hm : Even m
  · rw [chebyshevCoeff_even_eq_zero_of_odd hg_odd hm, mul_zero, zero_mul]
  · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hm
    have hT0 : (Polynomial.Chebyshev.T ℝ ((2 * r + 1 : ℕ) : ℤ)).eval (0 : ℝ) = 0 :=
      Polynomial.Chebyshev.T_eval_zero_of_odd (R := ℝ) ⟨(r : ℤ), by push_cast; ring⟩
    rw [hT0, mul_zero]

private lemma aeval_mulVec_eq_eval_zero_smul {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {u : n → ℝ} (hu : H *ᵥ u = 0) (P : ℝ[X]) :
    (Polynomial.aeval H P) *ᵥ u = P.eval 0 • u := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, hp, hq]
  | monomial k a =>
    cases k with
    | zero =>
      simp [Polynomial.monomial_zero_left, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    | succ m =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
        pow_succ, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero, smul_zero, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (Nat.succ_ne_zero m),
        mul_zero, zero_smul]

/-- **Counterexample (deterministic vs `𝔼` in Theorem 4.5, `ex_article.tex`, line 550)**:
on `triangleCycleComplex` (`k = 0`, `m_0 = m_1 = 3`, unit weights, `H = L_1^↓ / 3`,
`g = gerRamp 1`), for EVERY `0 < δ < 1`, EVERY `M : ℕ`, and EVERY `N_z ≥ 1`, there exists a valid
`±1` sign matrix `Z` (`Z_{σ, s}^2 = 1`) for which `|p̂_σ - p_σ| = 1 / 3 > δ / m_1`. -/
theorem counterexample_thm_error_deterministic {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (M : ℕ) {Nz : ℕ} (hNz : 0 < Nz) (σ : triangleCycleComplex.RealizationCell 1) :
    let K := triangleCycleComplex
    let w := K.unitSimplicialWeight
    let H := kidScaledOperator (weightedDownLaplacian K w 1) 3
    ∃ Z : Matrix (K.RealizationCell 1) (Fin Nz) ℝ,
      Nonempty (Fin Nz) ∧
      (∀ τ s, (Z τ s) ^ 2 = 1) ∧
      let pHat := kidKPMDiagEst (gerRamp 1) M Nz H Z σ /
        ∑ τ : K.RealizationCell 1, weightedGER K w 0 τ
      0 < δ / (K.faceCount 1 : ℝ) ∧
        δ / (K.faceCount 1 : ℝ) < |pHat - gerSamplingProb K w 0 σ| := by
  intro K w H
  let u : K.RealizationCell 1 → ℝ := fun e ↦
    if e = triEdge 1 then -1 else 1
  let Z : Matrix (K.RealizationCell 1) (Fin Nz) ℝ := Matrix.of fun e _ ↦ u e
  have hu_ker : H *ᵥ u = 0 := by
    ext e
    obtain ⟨a, rfl⟩ := triEdge_surjective e
    rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv triEdgeEquiv _ _ fun _ ↦ rfl,
      Fin.sum_univ_three]
    change H (triEdge a) (triEdge 0) * u (triEdge 0) +
        H (triEdge a) (triEdge 1) * u (triEdge 1) +
        H (triEdge a) (triEdge 2) * u (triEdge 2) = 0
    simp only [H, K, w, kidScaledOperator_def, Matrix.smul_apply, smul_eq_mul,
      tri_downLaplacian_apply, u, triEdge_injective.eq_iff]
    fin_cases a <;> norm_num
  have hQ0 : (korovkinChebyshevPoly M (gerRamp 1)).eval 0 = 0 :=
    korovkinChebyshevPoly_eval_zero_of_odd (fun x _ ↦ gerRamp_neg one_pos x) M
  have hQHu : (Polynomial.aeval H (korovkinChebyshevPoly M (gerRamp 1))) *ᵥ u = 0 := by
    rw [aeval_mulVec_eq_eval_zero_smul hu_ker, hQ0, zero_smul]
  have hEst0 : kidKPMDiagEst (gerRamp 1) M Nz H Z σ = 0 := by
    rw [kidKPMDiagEst_def, hutchinsonDiagMatrixEst_apply]
    have hcol : ∀ s : Fin Nz,
        hutchinsonDiagSample (Polynomial.aeval H (korovkinChebyshevPoly M (gerRamp 1)))
          (fun k ↦ Z k s) σ = 0 := fun s ↦ by
      rw [hutchinsonDiagSample_def, show (fun k ↦ Z k s) = u from rfl, hQHu, Pi.zero_apply,
        mul_zero]
    simp_rw [hcol, Finset.sum_const_zero, mul_zero]
  refine ⟨Z, Fin.pos_iff_nonempty.mp hNz,
    fun τ s ↦ by dsimp only [Z, Matrix.of_apply, u]; split_ifs <;> norm_num, ?_, ?_⟩
  · rw [faceCount_triangleCycleComplex_one]; positivity
  · simp only [K, w, hEst0, zero_div, zero_sub, abs_neg, tri_ger_vals.2.2.1 σ,
      faceCount_triangleCycleComplex_one]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith

/-- Necessary and sufficient condition on `N_z` (`64`, not `8`) for the Hutchinson variance term
in Theorem 4.5's proof (`ex_article.tex`, line 565) to satisfy
`2 K_inf / (π √N_z) ≤ (δ / (2 m_{k+1})) (m_k / 2)`. -/
theorem thm_error_nz_iff_sixty_four {K_inf δ mk mk1 : ℝ} (hK : 0 ≤ K_inf) (hδ : 0 < δ)
    (hmk : 0 < mk) (hmk1 : 0 < mk1) {Nz : ℕ} (hNz : 0 < Nz) :
    2 * K_inf / (Real.pi * Real.sqrt (Nz : ℝ)) ≤ (δ / (2 * mk1)) * (mk / 2) ↔
      (64 * K_inf ^ 2 / Real.pi ^ 2) * (mk1 ^ 2 / (δ ^ 2 * mk ^ 2)) ≤ (Nz : ℝ) := by
  have hNz_pos : (0 : ℝ) < (Nz : ℝ) := Nat.cast_pos.mpr hNz
  have hden_pos : 0 < Real.pi ^ 2 * (Nz : ℝ) := mul_pos (sq_pos_of_pos Real.pi_pos) hNz_pos
  have hsq :
      (2 * K_inf / (Real.pi * Real.sqrt (Nz : ℝ))) ^ 2 = 4 * K_inf ^ 2 / (Real.pi ^ 2 * Nz) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hNz_pos.le]; ring
  rw [← sq_le_sq₀ (by positivity) (by positivity), hsq, div_le_iff₀ hden_pos]
  have hmul :
      (4 * K_inf ^ 2 ≤ ((δ / (2 * mk1)) * (mk / 2)) ^ 2 * (Real.pi ^ 2 * (Nz : ℝ))) ↔
        (64 * K_inf ^ 2 / Real.pi ^ 2) * (mk1 ^ 2 / (δ ^ 2 * mk ^ 2)) ≤ (Nz : ℝ) := by
    have hcoeff_pos : 0 < Real.pi ^ 2 * (δ ^ 2 * mk ^ 2 / (16 * mk1 ^ 2)) := by positivity
    rw [show ((δ / (2 * mk1)) * (mk / 2)) ^ 2 * (Real.pi ^ 2 * (Nz : ℝ)) =
        (Real.pi ^ 2 * (δ ^ 2 * mk ^ 2 / (16 * mk1 ^ 2))) * (Nz : ℝ) by ring,
      show 4 * K_inf ^ 2 = (Real.pi ^ 2 * (δ ^ 2 * mk ^ 2 / (16 * mk1 ^ 2))) *
        ((64 * K_inf ^ 2 / Real.pi ^ 2) * (mk1 ^ 2 / (δ ^ 2 * mk ^ 2))) by
        field_simp [Real.pi_ne_zero, hδ.ne', hmk.ne', hmk1.ne']; ring]
    exact mul_le_mul_iff_right₀ hcoeff_pos
  exact hmul

/-- **Counterexample (factor `8` vs `64` in Theorem 4.5, `ex_article.tex`, lines 546 &
565–570)**: on `triangleCycleComplex` (`m_0 = m_1 = 3`) with `K_inf = 1`, `δ = 1`, and `N_z = 1`,
the paper's sample-size condition `N_z ≥ (8 K_inf² / π²) m_1² / (δ² m_0²)` holds, yet both the
required `64` threshold and the intermediate inequality
`2 K_inf / (π √N_z) ≤ (δ / (2 m_1)) (m_0 / 2)` fail strictly. -/
theorem counterexample_thm_error_factor_eight :
    let K := triangleCycleComplex
    let K_inf : ℝ := 1
    let δ : ℝ := 1
    let Nz : ℕ := 1
    (8 * K_inf ^ 2 / Real.pi ^ 2) *
        ((K.faceCount 1 : ℝ) ^ 2 / (δ ^ 2 * (K.faceCount 0 : ℝ) ^ 2)) ≤ (Nz : ℝ) ∧
      (Nz : ℝ) < (64 * K_inf ^ 2 / Real.pi ^ 2) *
        ((K.faceCount 1 : ℝ) ^ 2 / (δ ^ 2 * (K.faceCount 0 : ℝ) ^ 2)) ∧
      ((δ / (2 * (K.faceCount 1 : ℝ))) * ((K.faceCount 0 : ℝ) / 2)) <
        2 * K_inf / (Real.pi * Real.sqrt (Nz : ℝ)) := by
  intro K K_inf δ Nz
  rw [faceCount_triangleCycleComplex_zero, faceCount_triangleCycleComplex_one]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq_gt : 9 < Real.pi ^ 2 := by nlinarith
  have hpi_sq_lt : Real.pi ^ 2 < 10 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : (8 : ℝ) / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    simpa [K_inf, δ, Nz] using this
  · have : (1 : ℝ) < 64 / Real.pi ^ 2 := (one_lt_div (by positivity)).mpr (by linarith)
    simpa [K_inf, δ, Nz] using this
  · simp only [K_inf, δ, Nz, Nat.cast_ofNat, Nat.cast_one, Real.sqrt_one, mul_one]
    rw [lt_div_iff₀ Real.pi_pos]
    linarith

/-- **Counterexample (naive self-normalization in Theorem 4.5, `ex_article.tex`, lines
550 & 560–561)**: on `triangleCycleComplex` (`k = 0`, `m_1 = 3`, unit weights, `δ = 1 / 5`), an
estimator `rHat ≥ 0` satisfying `|rHat τ - r τ| ≤ (δ / m_1) ‖r‖₁` for every edge `τ` still fails
`|rHat σ / ‖rHat‖₁ - p σ| ≤ δ / m_1` under naive self-normalization (`1 / 12 > 1 / 15`). -/
theorem counterexample_thm_error_self_normalization :
    let K := triangleCycleComplex
    let w := K.unitSimplicialWeight
    let δ : ℝ := 1 / 5
    let rHat : K.RealizationCell 1 → ℝ :=
      fun τ ↦ if τ.1.1 = ({0, 1} : Finset (Fin 3)) then 8 / 15 else 4 / 5
    (∀ τ, 0 ≤ rHat τ) ∧
      0 < ∑ τ, rHat τ ∧
      (∀ τ, |rHat τ - weightedGER K w 0 τ| ≤
        (δ / (K.faceCount 1 : ℝ)) * ∑ ρ : K.RealizationCell 1, weightedGER K w 0 ρ) ∧
      ∃ σ : K.RealizationCell 1,
        δ / (K.faceCount 1 : ℝ) <
          |rHat σ / (∑ τ, rHat τ) - gerSamplingProb K w 0 σ| := by
  intro K w δ rHat
  have hsum_rhat : ∑ τ : K.RealizationCell 1, rHat τ = 32 / 15 := by
    rw [← Fintype.sum_equiv triEdgeEquiv _ _ fun _ ↦ rfl, Fin.sum_univ_three]
    change rHat (triEdge 0) + rHat (triEdge 1) + rHat (triEdge 2) = 32 / 15
    have h0 : (triEdge 0).1.1 = ({0, 1} : Finset (Fin 3)) := rfl
    have h1 : (triEdge 1).1.1 ≠ ({0, 1} : Finset (Fin 3)) := by decide
    have h2 : (triEdge 2).1.1 ≠ ({0, 1} : Finset (Fin 3)) := by decide
    simp only [rHat, h0, h1, h2, ↓reduceIte]
    norm_num
  refine ⟨fun τ ↦ by dsimp only [rHat]; split_ifs <;> norm_num, by rw [hsum_rhat]; norm_num,
    fun τ ↦ ?_, ⟨triEdge 0, ?_⟩⟩
  · rw [tri_ger_vals.1 τ, tri_ger_vals.2.1, faceCount_triangleCycleComplex_one]
    dsimp only [rHat, δ]
    split_ifs <;> norm_num
  · rw [hsum_rhat, tri_ger_vals.2.2.1, faceCount_triangleCycleComplex_one]
    have hrσ : rHat (triEdge 0) = 8 / 15 := by simp [rHat, triEdge]
    rw [hrσ]; norm_num

end Theorem45WitnessAndCounterexamples

/-! ### 3. Counterexample for Eq. `(4.16)` (Supremum Inside Expectation) -/

section Eq416Counterexample

private lemma measurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω] {s : Finset α}
    (hs : s.Nonempty) (φ : α → Ω → ℝ) (hφ : ∀ a ∈ s, Measurable (φ a)) :
    Measurable (fun ω ↦ s.sup' hs (fun a ↦ φ a ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    by_cases hse : s.Nonempty
    · have hrew : (fun ω ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun b ↦ φ b ω)) =
          fun ω ↦ max (φ a ω) (s.sup' hse (fun b ↦ φ b ω)) := by
        funext ω; exact Finset.sup'_insert hse (fun b ↦ φ b ω)
      rw [hrew]
      exact (hφ a (Finset.mem_insert_self a s)).max
        (ih hse fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
      simpa using hφ a (Finset.mem_insert_self a ∅)

private def walshQ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

private lemma walshQ4_transpose : walshQ4ᵀ = walshQ4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [walshQ4]

private lemma walshQ4_mul_self : walshQ4 * walshQ4 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [walshQ4] <;> norm_num

private def err1Eigs (r : Fin 4) : ℝ := ((r : ℝ) + 1) / 5

private def err1Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  walshQ4 * Matrix.diagonal err1Eigs * walshQ4

private lemma err1Mat_posSemidef : err1Mat.PosSemidef := by
  have hD : (Matrix.diagonal err1Eigs).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun r ↦ by dsimp [err1Eigs]; positivity
  have hrew : err1Mat = walshQ4 * Matrix.diagonal err1Eigs * walshQ4ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, walshQ4_transpose]; rfl
  rw [hrew]
  exact hD.mul_mul_conjTranspose_same walshQ4

private lemma err1Mat_le_one : err1Mat ≤ 1 := by
  have h1 : (1 : Matrix (Fin 4) (Fin 4) ℝ) = walshQ4 * 1 * walshQ4 := by
    rw [Matrix.mul_one, walshQ4_mul_self]
  have hsub : (1 : Matrix (Fin 4) (Fin 4) ℝ) - err1Mat =
      walshQ4 * Matrix.diagonal (fun r ↦ 1 - err1Eigs r) * walshQ4ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, walshQ4_transpose]
    nth_rw 1 [h1]
    rw [err1Mat, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [Matrix.le_iff, hsub]
  refine (Matrix.posSemidef_diagonal_iff.mpr fun r ↦ ?_).mul_mul_conjTranspose_same walshQ4
  fin_cases r <;> norm_num [err1Eigs]

private lemma spectrum_err1Mat_subset {x : ℝ} (hx : x ∈ spectrum ℝ err1Mat) :
    ∃ r : Fin 4, x = err1Eigs r := by
  by_contra hnone
  have hne : ∀ r : Fin 4, x - err1Eigs r ≠ 0 := fun r hr ↦ hnone ⟨r, sub_eq_zero.mp hr⟩
  have hdx : Matrix.diagonal (fun _ : Fin 4 ↦ x) = x • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hx1 : x • (1 : Matrix (Fin 4) (Fin 4) ℝ) =
      walshQ4 * Matrix.diagonal (fun _ ↦ x) * walshQ4 := by
    rw [hdx, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, walshQ4_mul_self]
  have hdiff : algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) x - err1Mat =
      walshQ4 * Matrix.diagonal (fun r ↦ x - err1Eigs r) * walshQ4 := by
    rw [Algebra.algebraMap_eq_smul_one, hx1, err1Mat, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  let invM : Matrix (Fin 4) (Fin 4) ℝ :=
    walshQ4 * Matrix.diagonal (fun r ↦ (x - err1Eigs r)⁻¹) * walshQ4
  have hmul1 : (algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) x - err1Mat) * invM = 1 := by
    rw [hdiff]
    calc (walshQ4 * Matrix.diagonal (fun r ↦ x - err1Eigs r) * walshQ4) *
          (walshQ4 * Matrix.diagonal (fun r ↦ (x - err1Eigs r)⁻¹) * walshQ4)
        = walshQ4 * (Matrix.diagonal (fun r ↦ x - err1Eigs r) *
            ((walshQ4 * walshQ4) * Matrix.diagonal (fun r ↦ (x - err1Eigs r)⁻¹))) * walshQ4 := by
            simp only [Matrix.mul_assoc]
      _ = walshQ4 * (Matrix.diagonal (fun r ↦ (x - err1Eigs r) * (x - err1Eigs r)⁻¹)) *
            walshQ4 := by rw [walshQ4_mul_self, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = walshQ4 * 1 * walshQ4 := by
            rw [show Matrix.diagonal (fun r ↦ (x - err1Eigs r) * (x - err1Eigs r)⁻¹) = 1 from
              (congrArg Matrix.diagonal (funext fun r ↦ mul_inv_cancel₀ (hne r))).trans
                Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, walshQ4_mul_self]
  have hmul2 : invM * (algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) x - err1Mat) = 1 := by
    rw [hdiff]
    calc (walshQ4 * Matrix.diagonal (fun r ↦ (x - err1Eigs r)⁻¹) * walshQ4) *
          (walshQ4 * Matrix.diagonal (fun r ↦ x - err1Eigs r) * walshQ4)
        = walshQ4 * (Matrix.diagonal (fun r ↦ (x - err1Eigs r)⁻¹) *
            ((walshQ4 * walshQ4) * Matrix.diagonal (fun r ↦ x - err1Eigs r))) * walshQ4 := by
            simp only [Matrix.mul_assoc]
      _ = walshQ4 * (Matrix.diagonal (fun r ↦ (x - err1Eigs r)⁻¹ * (x - err1Eigs r))) *
            walshQ4 := by rw [walshQ4_mul_self, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = walshQ4 * 1 * walshQ4 := by
            rw [show Matrix.diagonal (fun r ↦ (x - err1Eigs r)⁻¹ * (x - err1Eigs r)) = 1 from
              (congrArg Matrix.diagonal (funext fun r ↦ inv_mul_cancel₀ (hne r))).trans
                Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, walshQ4_mul_self]
  exact absurd hx (spectrum.notMem_iff.mpr ⟨⟨_, invM, hmul1, hmul2⟩, rfl⟩)

private lemma err1Mat_pow (k : ℕ) :
    err1Mat ^ k = walshQ4 * Matrix.diagonal (fun r ↦ err1Eigs r ^ k) * walshQ4 := by
  induction k with
  | zero =>
    rw [pow_zero]; simp_rw [pow_zero]
    rw [Matrix.diagonal_one, Matrix.mul_one, walshQ4_mul_self]
  | succ m ih =>
    rw [pow_succ, ih, err1Mat]
    calc (walshQ4 * Matrix.diagonal (fun r ↦ err1Eigs r ^ m) * walshQ4) *
          (walshQ4 * Matrix.diagonal err1Eigs * walshQ4)
        = walshQ4 * (Matrix.diagonal (fun r ↦ err1Eigs r ^ m) *
            ((walshQ4 * walshQ4) * Matrix.diagonal err1Eigs)) * walshQ4 := by
            simp only [Matrix.mul_assoc]
      _ = walshQ4 * (Matrix.diagonal (fun r ↦ err1Eigs r ^ m) * Matrix.diagonal err1Eigs) *
            walshQ4 := by rw [walshQ4_mul_self, Matrix.one_mul]
      _ = walshQ4 * Matrix.diagonal (fun r ↦ err1Eigs r ^ (m + 1)) * walshQ4 := by
            rw [Matrix.diagonal_mul_diagonal]; simp only [pow_succ]

private lemma aeval_err1Mat (P : ℝ[X]) :
    Polynomial.aeval err1Mat P =
      walshQ4 * Matrix.diagonal (fun r ↦ P.eval (err1Eigs r)) * walshQ4 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, err1Mat_pow,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

private lemma cfc_err1Mat (f : ℝ → ℝ) :
    cfc f err1Mat = walshQ4 * Matrix.diagonal (fun r ↦ f (err1Eigs r)) * walshQ4 := by
  let L (r : Fin 4) : ℝ[X] := ∏ s ∈ Finset.univ.erase r,
    (Polynomial.C ((err1Eigs r - err1Eigs s)⁻¹) * (Polynomial.X - Polynomial.C (err1Eigs s)))
  let P : ℝ[X] := ∑ r : Fin 4, Polynomial.C (f (err1Eigs r)) * L r
  have hLeval : ∀ r t : Fin 4, (L r).eval (err1Eigs t) = if r = t then 1 else 0 := fun r t ↦ by
    dsimp only [L]
    rw [Polynomial.eval_prod]
    by_cases hrt : r = t
    · subst hrt; simp only [↓reduceIte]
      refine Finset.prod_eq_one fun s hs ↦ ?_
      have hne : r ≠ s := (Finset.mem_erase.mp hs).1.symm
      have hsub : err1Eigs r - err1Eigs s ≠ 0 := by
        fin_cases r <;> fin_cases s <;> first | exact absurd rfl hne | norm_num [err1Eigs]
      simp [inv_mul_cancel₀ hsub]
    · simp only [hrt, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hrt, Finset.mem_univ t⟩) ?_
      simp
  have hPeval : ∀ t : Fin 4, P.eval (err1Eigs t) = f (err1Eigs t) := fun t ↦ by
    change (Polynomial.evalRingHom (err1Eigs t)) P = f (err1Eigs t)
    dsimp only [P]
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hLeval,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heq : Set.EqOn f (fun x ↦ P.eval x) (spectrum ℝ err1Mat) := fun x hx ↦ by
    obtain ⟨r, rfl⟩ := spectrum_err1Mat_subset hx
    exact (hPeval r).symm
  rw [cfc_congr heq, cfc_polynomial_eval_eq_aeval err1Mat_posSemidef.isHermitian P, aeval_err1Mat]
  congr 2; exact congrArg Matrix.diagonal (funext hPeval)

private lemma integral_localDensityOfStates_err1Mat (f : ℝ → ℝ) :
    ∫ x, f x ∂(localDensityOfStates err1Mat 0) = (1 / 4 : ℝ) * ∑ r : Fin 4, f (err1Eigs r) := by
  rw [integral_localDensityOfStates err1Mat_posSemidef.isHermitian 0 f, cfc_err1Mat,
    Matrix.mul_apply, Fin.sum_univ_four, Finset.mul_sum]
  have hrow : ∀ r : Fin 4, (walshQ4 * Matrix.diagonal (fun s ↦ f (err1Eigs s))) 0 r =
      (1 / 2 : ℝ) * f (err1Eigs r) := fun r ↦ by
    rw [Matrix.mul_diagonal]; fin_cases r <;> simp [walshQ4]
  have hcol : ∀ r : Fin 4, walshQ4 r 0 = 1 / 2 := fun r ↦ by fin_cases r <;> simp [walshQ4]
  simp_rw [hrow, hcol]
  rw [Fin.sum_univ_four]
  ring

private lemma integral_Ioi_localDensityOfStates_err1Mat (f : ℝ → ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), f x ∂(localDensityOfStates err1Mat 0) =
      (1 / 4 : ℝ) * ∑ r : Fin 4, f (err1Eigs r) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi, integral_localDensityOfStates_err1Mat]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Set.indicator_of_mem (show (0 : ℝ) < err1Eigs r by dsimp [err1Eigs]; positivity)]

private def err1SmoothKernel (u : ℝ) : ℝ :=
  expNegInvGlue (1 - 100 * u ^ 2) * Real.exp 1

private lemma err1SmoothKernel_contDiff : ContDiff ℝ (⊤ : ℕ∞) err1SmoothKernel :=
  (expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))).mul contDiff_const

private lemma err1SmoothKernel_bounds (u : ℝ) :
    0 ≤ err1SmoothKernel u ∧ err1SmoothKernel u ≤ 1 := by
  dsimp only [err1SmoothKernel]
  refine ⟨mul_nonneg (expNegInvGlue.nonneg _) (Real.exp_pos 1).le, ?_⟩
  have hle : expNegInvGlue (1 - 100 * u ^ 2) ≤ expNegInvGlue 1 :=
    expNegInvGlue.monotone (by linarith [sq_nonneg u])
  have h1 : expNegInvGlue (1 : ℝ) = Real.exp (-1) := by
    simp [expNegInvGlue, not_le.mpr (zero_lt_one' ℝ)]
  calc expNegInvGlue (1 - 100 * u ^ 2) * Real.exp 1
      ≤ Real.exp (-1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (hle.trans_eq h1) (Real.exp_pos 1).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma err1SmoothKernel_zero : err1SmoothKernel 0 = 1 := by
  simp [err1SmoothKernel, expNegInvGlue, not_le.mpr (zero_lt_one' ℝ), ← Real.exp_add]

private lemma err1SmoothKernel_eq_zero_of_abs {u : ℝ} (hu : (1 / 10 : ℝ) ≤ |u|) :
    err1SmoothKernel u = 0 := by
  have hsq : (1 / 100 : ℝ) ≤ u ^ 2 := by
    have : (1 / 10 : ℝ) ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
    rw [sq_abs] at this
    linarith
  rw [err1SmoothKernel, expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]

private lemma err1SmoothKernel_lipschitz (x y : ℝ) :
    |err1SmoothKernel x - err1SmoothKernel y| ≤ 120 * |x - y| := by
  have hd : ∀ u : ℝ, HasDerivAt err1SmoothKernel
      (((1 - 100 * u ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 - 100 * u ^ 2)) * (-200 * u) *
        Real.exp 1) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 100 * t ^ 2) (-200 * u) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      convert (hasDerivAt_const u (1 : ℝ)).sub (hsq.const_mul (100 : ℝ)) using 1
      ring
    have h2 : HasDerivAt (expNegInvGlue ∘ fun t : ℝ ↦ 1 - 100 * t ^ 2)
        (((1 - 100 * u ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 - 100 * u ^ 2)) * (-200 * u)) u :=
      (expNegInvGlue.hasDerivAt (1 - 100 * u ^ 2)).comp u h1
    exact h2.mul_const (Real.exp 1)
  have hbound : ∀ u : ℝ,
      ‖((1 - 100 * u ^ 2)⁻¹ ^ 2 * expNegInvGlue (1 - 100 * u ^ 2)) * (-200 * u) *
          Real.exp 1‖ ≤ 120 := fun u ↦ by
    rw [Real.norm_eq_abs]
    rcases le_or_gt (1 - 100 * u ^ 2) 0 with hu | hu
    · simp [expNegInvGlue.zero_of_nonpos hu]
    · have hu_sq : u ^ 2 < 1 / 100 := by linarith
      have hu_abs : |u| < 1 / 10 := by
        rw [← sq_lt_sq₀ (abs_nonneg u) (by norm_num : (0 : ℝ) ≤ 1 / 10), sq_abs]
        linarith
      have h200 : |-200 * u| ≤ 20 := by
        rw [abs_mul, show |(-200 : ℝ)| = 200 by norm_num]
        linarith
      set t : ℝ := (1 - 100 * u ^ 2)⁻¹
      have ht_pos : 0 < t := inv_pos.mpr hu
      have hglue : expNegInvGlue (1 - 100 * u ^ 2) = Real.exp (-t) := by
        simp [expNegInvGlue, hu.not_ge, t]
      have hsum : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
        have hs := Real.sum_le_exp_of_nonneg ht_pos.le 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, pow_zero, div_one, pow_one, Nat.cast_one] at hs
        linarith
      have hquad : t ^ 2 * Real.exp (-t) ≤ 2 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos t)]
        linarith
      have hexp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      rw [hglue, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_pos (-t)).le),
        abs_of_pos (Real.exp_pos 1)]
      calc (t ^ 2 * Real.exp (-t)) * |-200 * u| * Real.exp 1
          ≤ 2 * 20 * 3 := by gcongr
        _ = 120 := by norm_num
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hd u).hasDerivWithinAt) (fun u _ ↦ hbound u) (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hmv

private lemma max_lipschitz_of {f g : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    (hg : ∀ x y : ℝ, |g x - g y| ≤ L * |x - y|) (x y : ℝ) :
    |max (f x) (g x) - max (f y) (g y)| ≤ L * |x - y| := by
  have hhalf : ∀ a b : ℝ, max (f a) (g a) ≤ max (f b) (g b) + L * |a - b| := fun a b ↦
    max_le
      (by linarith [(abs_le.mp (hf a b)).2, le_max_left (f b) (g b)])
      (by linarith [(abs_le.mp (hg a b)).2, le_max_right (f b) (g b)])
  have h1 := hhalf x y
  have h2 := hhalf y x
  rw [abs_sub_comm y x] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma err1SmoothKernel_sum_pos_eq_max (x : ℝ) :
    (∑ r : Fin 4, err1SmoothKernel (x - err1Eigs r)) =
      max (err1SmoothKernel (x - err1Eigs 0))
        (max (err1SmoothKernel (x - err1Eigs 1))
          (max (err1SmoothKernel (x - err1Eigs 2)) (err1SmoothKernel (x - err1Eigs 3)))) := by
  have hnn := fun r ↦ (err1SmoothKernel_bounds (x - err1Eigs r)).1
  have hz := fun {u : ℝ} (h : (1 / 10 : ℝ) ≤ |u|) ↦ err1SmoothKernel_eq_zero_of_abs h
  rw [Fin.sum_univ_four]
  by_cases h1 : x ≤ 3 / 10
  · have e1 : err1SmoothKernel (x - err1Eigs 1) = 0 :=
      hz (le_trans (by norm_num [err1Eigs]; linarith) (neg_le_abs _))
    have e2 : err1SmoothKernel (x - err1Eigs 2) = 0 :=
      hz (le_trans (by norm_num [err1Eigs]; linarith) (neg_le_abs _))
    have e3 : err1SmoothKernel (x - err1Eigs 3) = 0 :=
      hz (le_trans (by norm_num [err1Eigs]; linarith) (neg_le_abs _))
    rw [e1, e2, e3, max_self, max_self, max_eq_left (hnn 0)]; ring
  · by_cases h2 : x ≤ 5 / 10
    · have e0 : err1SmoothKernel (x - err1Eigs 0) = 0 :=
        hz (le_trans (by norm_num [err1Eigs]; linarith) (le_abs_self _))
      have e2 : err1SmoothKernel (x - err1Eigs 2) = 0 :=
        hz (le_trans (by norm_num [err1Eigs]; linarith) (neg_le_abs _))
      have e3 : err1SmoothKernel (x - err1Eigs 3) = 0 :=
        hz (le_trans (by norm_num [err1Eigs]; linarith) (neg_le_abs _))
      rw [e0, e2, e3, max_self, max_eq_left (hnn 1), max_eq_right (hnn 1)]; ring
    · by_cases h3 : x ≤ 7 / 10
      · have e0 : err1SmoothKernel (x - err1Eigs 0) = 0 :=
          hz (le_trans (by norm_num [err1Eigs]; linarith) (le_abs_self _))
        have e1 : err1SmoothKernel (x - err1Eigs 1) = 0 :=
          hz (le_trans (by norm_num [err1Eigs]; linarith) (le_abs_self _))
        have e3 : err1SmoothKernel (x - err1Eigs 3) = 0 :=
          hz (le_trans (by norm_num [err1Eigs]; linarith) (neg_le_abs _))
        rw [e0, e1, e3, max_eq_left (hnn 2), max_eq_right (hnn 2), max_eq_right (hnn 2)]; ring
      · have e0 : err1SmoothKernel (x - err1Eigs 0) = 0 :=
          hz (le_trans (by norm_num [err1Eigs]; linarith) (le_abs_self _))
        have e1 : err1SmoothKernel (x - err1Eigs 1) = 0 :=
          hz (le_trans (by norm_num [err1Eigs]; linarith) (le_abs_self _))
        have e2 : err1SmoothKernel (x - err1Eigs 2) = 0 :=
          hz (le_trans (by norm_num [err1Eigs]; linarith) (le_abs_self _))
        rw [e0, e1, e2, max_eq_right (hnn 3), max_eq_right (hnn 3), max_eq_right (hnn 3)]; ring

private lemma err1SmoothKernel_sum_neg_eq_max (x : ℝ) :
    (∑ r : Fin 4, err1SmoothKernel (x + err1Eigs r)) =
      max (err1SmoothKernel (x + err1Eigs 0))
        (max (err1SmoothKernel (x + err1Eigs 1))
          (max (err1SmoothKernel (x + err1Eigs 2)) (err1SmoothKernel (x + err1Eigs 3)))) := by
  have heq : ∀ r : Fin 4,
      err1SmoothKernel (x + err1Eigs r) = err1SmoothKernel ((-x) - err1Eigs r) := fun r ↦ by
    dsimp only [err1SmoothKernel]
    rw [show (x + err1Eigs r) ^ 2 = ((-x) - err1Eigs r) ^ 2 by ring]
  simp_rw [heq]
  exact err1SmoothKernel_sum_pos_eq_max (-x)

private lemma err1_h0_eval (x : ℝ) :
    (∫ t, err1SmoothKernel (x - t) ∂(symmetrizedLDoSPos err1Mat 0)) -
      (∫ t, err1SmoothKernel (x - t) ∂(symmetrizedLDoSNeg err1Mat 0)) =
      (1 / 4 : ℝ) * ∑ r : Fin 4, (err1SmoothKernel (x - err1Eigs r) -
        err1SmoothKernel (x + err1Eigs r)) := by
  rw [integral_symmetrizedLDoS err1Mat 0 (fun t ↦ err1SmoothKernel (x - t)),
    integral_Ioi_localDensityOfStates_err1Mat]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ by rw [sub_neg_eq_add]

private lemma err1_h0_lipschitz (x y : ℝ) :
    let h0 : ℝ → ℝ := fun μ ↦
      (∫ t, err1SmoothKernel (μ - t) ∂(symmetrizedLDoSPos err1Mat 0)) -
        (∫ t, err1SmoothKernel (μ - t) ∂(symmetrizedLDoSNeg err1Mat 0))
    |h0 x - h0 y| ≤ (30 : ℝ) * |x - y| := by
  intro h0
  let ψPos : ℝ → ℝ := fun μ ↦ ∑ r : Fin 4, err1SmoothKernel (μ - err1Eigs r)
  let ψNeg : ℝ → ℝ := fun μ ↦ ∑ r : Fin 4, err1SmoothKernel (μ + err1Eigs r)
  have hψPos_lip : ∀ a b : ℝ, |ψPos a - ψPos b| ≤ 120 * |a - b| := fun a b ↦ by
    simp only [ψPos, err1SmoothKernel_sum_pos_eq_max]
    have hK := fun r : Fin 4 ↦ fun u v : ℝ ↦
      (err1SmoothKernel_lipschitz (u - err1Eigs r) (v - err1Eigs r)).trans_eq
        (by rw [show u - err1Eigs r - (v - err1Eigs r) = u - v by ring])
    exact max_lipschitz_of (hK 0) (max_lipschitz_of (hK 1)
      (max_lipschitz_of (hK 2) (hK 3))) a b
  have hψNeg_lip : ∀ a b : ℝ, |ψNeg a - ψNeg b| ≤ 120 * |a - b| := fun a b ↦ by
    simp only [ψNeg, err1SmoothKernel_sum_neg_eq_max]
    have hK := fun r : Fin 4 ↦ fun u v : ℝ ↦
      (err1SmoothKernel_lipschitz (u + err1Eigs r) (v + err1Eigs r)).trans_eq
        (by rw [show u + err1Eigs r - (v + err1Eigs r) = u - v by ring])
    exact max_lipschitz_of (hK 0) (max_lipschitz_of (hK 1)
      (max_lipschitz_of (hK 2) (hK 3))) a b
  have hψPos_zero : ∀ μ : ℝ, μ ≤ 1 / 10 → ψPos μ = 0 := fun μ hμ ↦ by
    dsimp only [ψPos]; refine Finset.sum_eq_zero fun r _ ↦ err1SmoothKernel_eq_zero_of_abs ?_
    have hr : (1 / 5 : ℝ) ≤ err1Eigs r := by fin_cases r <;> norm_num [err1Eigs]
    exact le_trans (by linarith) (neg_le_abs _)
  have hψNeg_zero : ∀ μ : ℝ, -(1 / 10 : ℝ) ≤ μ → ψNeg μ = 0 := fun μ hμ ↦ by
    dsimp only [ψNeg]; refine Finset.sum_eq_zero fun r _ ↦ err1SmoothKernel_eq_zero_of_abs ?_
    have hr : (1 / 5 : ℝ) ≤ err1Eigs r := by fin_cases r <;> norm_num [err1Eigs]
    exact le_trans (by linarith) (le_abs_self _)
  have hψPos_bd : ∀ μ : ℝ, 0 ≤ ψPos μ ∧ ψPos μ ≤ 1 := fun μ ↦ by
    dsimp only [ψPos]; rw [err1SmoothKernel_sum_pos_eq_max]
    have h := fun r ↦ err1SmoothKernel_bounds (μ - err1Eigs r)
    exact ⟨le_max_of_le_left (h 0).1,
      max_le (h 0).2 (max_le (h 1).2 (max_le (h 2).2 (h 3).2))⟩
  have hψNeg_bd : ∀ μ : ℝ, 0 ≤ ψNeg μ ∧ ψNeg μ ≤ 1 := fun μ ↦ by
    dsimp only [ψNeg]; rw [err1SmoothKernel_sum_neg_eq_max]
    have h := fun r ↦ err1SmoothKernel_bounds (μ + err1Eigs r)
    exact ⟨le_max_of_le_left (h 0).1,
      max_le (h 0).2 (max_le (h 1).2 (max_le (h 2).2 (h 3).2))⟩
  have hφ_lip : ∀ a b : ℝ, a ≤ b →
      |(ψPos a - ψNeg a) - (ψPos b - ψNeg b)| ≤ 120 * |a - b| := fun a b hab ↦ by
    by_cases ha : -(1 / 10 : ℝ) ≤ a
    · rw [hψNeg_zero a ha, hψNeg_zero b (le_trans ha hab), sub_zero, sub_zero]
      exact hψPos_lip a b
    · by_cases hb : b ≤ 1 / 10
      · rw [hψPos_zero a (le_trans hab hb), hψPos_zero b hb, zero_sub, zero_sub,
          show (-ψNeg a - -ψNeg b) = -(ψNeg a - ψNeg b) by ring, abs_neg]
        exact hψNeg_lip a b
      · rw [hψPos_zero a (by linarith), hψNeg_zero b (by linarith), zero_sub, sub_zero]
        have hsum_nn : 0 ≤ ψNeg a + ψPos b := add_nonneg (hψNeg_bd a).1 (hψPos_bd b).1
        have hsum_le : ψNeg a + ψPos b ≤ 2 := by linarith [(hψNeg_bd a).2, (hψPos_bd b).2]
        have hdist : (1 / 5 : ℝ) ≤ b - a := by linarith
        rw [show (-ψNeg a - ψPos b) = -(ψNeg a + ψPos b) by ring, abs_neg,
          abs_of_nonneg hsum_nn, abs_of_nonpos (sub_nonpos.mpr hab)]
        linarith
  have hrew : ∀ μ : ℝ, h0 μ = (1 / 4 : ℝ) * (ψPos μ - ψNeg μ) := fun μ ↦ by
    dsimp only [h0, ψPos, ψNeg]
    rw [err1_h0_eval, Finset.sum_sub_distrib]
  rw [hrew x, hrew y, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rcases le_total x y with hxy | hyx
  · linarith [hφ_lip x y hxy]
  · rw [abs_sub_comm (ψPos x - ψNeg x), abs_sub_comm x y]
    linarith [hφ_lip y x hyx]

private lemma err1SmoothKernel_add_eigs_eq_zero (r s : Fin 4) :
    err1SmoothKernel (err1Eigs r + err1Eigs s) = 0 := by
  refine err1SmoothKernel_eq_zero_of_abs ?_
  have hr : (1 / 5 : ℝ) ≤ err1Eigs r := by fin_cases r <;> norm_num [err1Eigs]
  have hs : (1 / 5 : ℝ) ≤ err1Eigs s := by fin_cases s <;> norm_num [err1Eigs]
  exact le_trans (by linarith) (le_abs_self _)

private lemma err1SmoothKernel_sub_eigs_eq (r s : Fin 4) :
    err1SmoothKernel (err1Eigs r - err1Eigs s) = if s = r then 1 else 0 := by
  by_cases hsr : s = r
  · subst hsr; simp [err1SmoothKernel_zero]
  · simp only [hsr, ↓reduceIte]
    refine err1SmoothKernel_eq_zero_of_abs ?_
    fin_cases r <;> fin_cases s <;> first | exact absurd rfl hsr | norm_num [err1Eigs]

private lemma err1_h0_eval_eigs (r : Fin 4) :
    (∫ t, err1SmoothKernel (err1Eigs r - t) ∂(symmetrizedLDoSPos err1Mat 0)) -
      (∫ t, err1SmoothKernel (err1Eigs r - t) ∂(symmetrizedLDoSNeg err1Mat 0)) = 1 / 4 := by
  rw [err1_h0_eval]
  simp only [err1SmoothKernel_sub_eigs_eq, err1SmoothKernel_add_eigs_eq_zero, sub_zero]
  norm_num

private lemma walsh_sign_max_lower (z : Fin 4 → ℝ) (hz : ∀ k : Fin 4, z k ^ 2 = 1) :
    ∃ r : Fin 4,
      |(1 / 4 : ℝ) * z 0 * ∑ k : Fin 4, (2 * walshQ4 r k) * z k - 1 / 4| = 3 / 4 := by
  have hz0 := sq_eq_one_iff.mp (hz 0)
  have hz1 := sq_eq_one_iff.mp (hz 1)
  have hz2 := sq_eq_one_iff.mp (hz 2)
  have hz3 := sq_eq_one_iff.mp (hz 3)
  let w : Fin 4 → ℝ := fun k ↦ z 0 * z k
  have hw0 : w 0 = 1 := by dsimp only [w]; nlinarith [hz 0]
  have hw1 : w 1 = 1 ∨ w 1 = -1 := by
    rcases hz0 with h0 | h0 <;> rcases hz1 with h1 | h1 <;> simp [w, h0, h1]
  have hw2 : w 2 = 1 ∨ w 2 = -1 := by
    rcases hz0 with h0 | h0 <;> rcases hz2 with h2 | h2 <;> simp [w, h0, h2]
  have hw3 : w 3 = 1 ∨ w 3 = -1 := by
    rcases hz0 with h0 | h0 <;> rcases hz3 with h3 | h3 <;> simp [w, h0, h3]
  have hrew : ∀ r : Fin 4,
      (1 / 4 : ℝ) * z 0 * ∑ k : Fin 4, (2 * walshQ4 r k) * z k =
        (1 / 4 : ℝ) * ∑ k : Fin 4, (2 * walshQ4 r k) * w k := fun r ↦ by
    rw [mul_assoc, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [w]; ring
  simp_rw [hrew, Fin.sum_univ_four, hw0]
  rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2 <;> rcases hw3 with h3 | h3
  · exact ⟨0, by simp [walshQ4, h1, h2, h3]; norm_num⟩
  · exact ⟨3, by simp [walshQ4, h1, h2, h3]; norm_num⟩
  · exact ⟨1, by simp [walshQ4, h1, h2, h3]; norm_num⟩
  · exact ⟨2, by simp [walshQ4, h1, h2, h3]; norm_num⟩
  · exact ⟨2, by simp [walshQ4, h1, h2, h3]; norm_num⟩
  · exact ⟨1, by simp [walshQ4, h1, h2, h3]; norm_num⟩
  · exact ⟨3, by simp [walshQ4, h1, h2, h3]; norm_num⟩
  · exact ⟨0, by simp [walshQ4, h1, h2, h3]; norm_num⟩

/-- **Counterexample for Eq. `(4.16)` (`\label{eq:err1}`, `ex_article.tex`, lines
520–526, supremum inside expectation)**: on the `4 × 4` normalized Walsh–Hadamard eigenmatrix
`H = Q diag(1/5, 2/5, 3/5, 4/5) Q` (`0 ≤ H ≤ 1`) with smooth bump kernel
`K(u) = expNegInvGlue (1 - 100 * u ^ 2) * Real.exp 1` (`ContDiff ℝ (⊤ : ℕ∞) K`, `K_∞ = 1`,
mollified Lipschitz constant `Lip(h^{(0)}) ≤ 30`), at `Δh = 1`, `M = 1000000`, `N_z = 1`, on
**every** Rademacher probability space `(Ω, P, Z)` satisfying `(Z ω j 0)² = 1` a.e. (jointly
inhabited by `exists_rademacher_matrix_space`), the inside-expectation supremum
`𝔼[max_r |ĥ_M^{(0)}(λ_r) - h^{(0)}(λ_r)|]` strictly exceeds
`(1 / Δh) (6 L / M + 2 K_∞ / (π √N_z))`. -/
theorem counterexample_eq_err1_sup_inside_expectation :
    let Q : Matrix (Fin 4) (Fin 4) ℝ :=
      (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]
    let lam : Fin 4 → ℝ := fun r ↦ ((r : ℝ) + 1) / 5
    let H : Matrix (Fin 4) (Fin 4) ℝ := Q * Matrix.diagonal lam * Q
    let K : ℝ → ℝ := fun u ↦ expNegInvGlue (1 - 100 * u ^ 2) * Real.exp 1
    let h0 : ℝ → ℝ := fun μ ↦
      (∫ x, K (μ - x) ∂(symmetrizedLDoSPos H 0)) -
        (∫ x, K (μ - x) ∂(symmetrizedLDoSNeg H 0))
    let g : Fin 4 → ℝ → ℝ := fun r x ↦ K (lam r - x) - K (lam r + x)
    let L : ℝ := 30
    let K_inf : ℝ := 1
    let M : ℕ := 1000000
    let Nz : ℕ := 1
    let Δh : ℝ := 1
    H.PosSemidef ∧
      H ≤ 1 ∧
      ContDiff ℝ (⊤ : ℕ∞) K ∧
      (∀ u : ℝ, 0 ≤ K u ∧ K u ≤ K_inf) ∧
      (∀ x y : ℝ, |h0 x - h0 y| ≤ L * |x - y|) ∧
      (∀ r : Fin 4,
        h0 (lam r) = ∫ x in Set.Ioi (0 : ℝ), g r x ∂(localDensityOfStates H 0) ∧
          h0 (lam r) = 1 / 4) ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          (Z : Ω → Matrix (Fin 4) (Fin Nz) ℝ),
          (∀ j s, Measurable fun ω ↦ Z ω j s) →
          (∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) →
          (1 / Δh) * (6 * L / (M : ℝ) + 2 * K_inf / (Real.pi * Real.sqrt (Nz : ℝ))) <
            ∫ ω, Finset.univ.sup' Finset.univ_nonempty
              (fun r : Fin 4 ↦
                |kidHistogramEst Δh (g r) M Nz H (Z ω) 0 - h0 (lam r)|) ∂P) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
          (Z : Ω → Matrix (Fin 4) (Fin Nz) ℝ),
          IsProbabilityMeasure P ∧
          iIndepFun (fun p : Fin 4 × Fin Nz ↦ fun ω ↦ Z ω p.1 p.2) P ∧
          (∀ j s, Measurable fun ω ↦ Z ω j s) ∧
          (∀ j s, ∫ ω, Z ω j s ∂P = 0) ∧
          (∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1)) := by
  intro Q lam H K h0 g L K_inf M Nz Δh
  dsimp only [M, Nz]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  change err1Mat.PosSemidef ∧ err1Mat ≤ 1 ∧
    ContDiff ℝ (⊤ : ℕ∞) err1SmoothKernel ∧
    (∀ u : ℝ, 0 ≤ err1SmoothKernel u ∧ err1SmoothKernel u ≤ 1) ∧
    (∀ x y : ℝ, |h0 x - h0 y| ≤ (30 : ℝ) * |x - y|) ∧
    (∀ r : Fin 4,
      h0 (err1Eigs r) = ∫ x in Set.Ioi (0 : ℝ), g r x ∂(localDensityOfStates err1Mat 0) ∧
        h0 (err1Eigs r) = 1 / 4) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (Z : Ω → Matrix (Fin 4) (Fin 1) ℝ),
        (∀ j s, Measurable fun ω ↦ Z ω j s) →
        (∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1) →
        (1 / 1 : ℝ) * (6 * (30 : ℝ) / (1000000 : ℝ) +
            2 * 1 / (Real.pi * Real.sqrt (1 : ℝ))) <
          ∫ ω, Finset.univ.sup' Finset.univ_nonempty
            (fun r : Fin 4 ↦
              |kidHistogramEst 1 (g r) 1000000 1 err1Mat (Z ω) 0 - h0 (err1Eigs r)|) ∂P) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (Z : Ω → Matrix (Fin 4) (Fin 1) ℝ),
        IsProbabilityMeasure P ∧
        iIndepFun (fun p : Fin 4 × Fin 1 ↦ fun ω ↦ Z ω p.1 p.2) P ∧
        (∀ j s, Measurable fun ω ↦ Z ω j s) ∧
        (∀ j s, ∫ ω, Z ω j s ∂P = 0) ∧
        (∀ j s, ∀ᵐ ω ∂P, (Z ω j s) ^ 2 = 1))
  have hg_lip : ∀ r : Fin 4, ∀ x y : ℝ, |g r x - g r y| ≤ 240 * |x - y| := fun r x y ↦ by
    dsimp only [g, K]
    have h1 : |err1SmoothKernel (err1Eigs r - x) - err1SmoothKernel (err1Eigs r - y)| ≤
        120 * |x - y| :=
      (err1SmoothKernel_lipschitz _ _).trans_eq (by
        rw [show err1Eigs r - x - (err1Eigs r - y) = -(x - y) by ring, abs_neg])
    have h2 : |err1SmoothKernel (err1Eigs r + x) - err1SmoothKernel (err1Eigs r + y)| ≤
        120 * |x - y| :=
      (err1SmoothKernel_lipschitz _ _).trans_eq (by
        rw [show err1Eigs r + x - (err1Eigs r + y) = x - y by ring])
    calc |(err1SmoothKernel (err1Eigs r - x) - err1SmoothKernel (err1Eigs r + x)) -
            (err1SmoothKernel (err1Eigs r - y) - err1SmoothKernel (err1Eigs r + y))|
        = |(err1SmoothKernel (err1Eigs r - x) - err1SmoothKernel (err1Eigs r - y)) -
            (err1SmoothKernel (err1Eigs r + x) - err1SmoothKernel (err1Eigs r + y))| := by ring_nf
      _ ≤ |err1SmoothKernel (err1Eigs r - x) - err1SmoothKernel (err1Eigs r - y)| +
            |err1SmoothKernel (err1Eigs r + x) - err1SmoothKernel (err1Eigs r + y)| := abs_sub _ _
      _ ≤ 120 * |x - y| + 120 * |x - y| := add_le_add h1 h2
      _ = 240 * |x - y| := by ring
  have hg_val : ∀ r s : Fin 4, g r (err1Eigs s) = if s = r then 1 else 0 := fun r s ↦ by
    dsimp only [g, K, lam]
    change err1SmoothKernel (err1Eigs r - err1Eigs s) -
        err1SmoothKernel (err1Eigs r + err1Eigs s) = if s = r then 1 else 0
    rw [err1SmoothKernel_sub_eigs_eq, err1SmoothKernel_add_eigs_eq_zero, sub_zero]
  refine ⟨err1Mat_posSemidef, err1Mat_le_one, err1SmoothKernel_contDiff, err1SmoothKernel_bounds,
    err1_h0_lipschitz, fun r ↦ ?_, ?_, exists_rademacher_matrix_space (n := Fin 4) 1⟩
  · refine ⟨?_, err1_h0_eval_eigs r⟩
    dsimp only [h0, g, K]
    have hH_eq : H = err1Mat := rfl
    have hlam_eq : lam = err1Eigs := rfl
    rw [hH_eq, hlam_eq,
      integral_symmetrizedLDoS err1Mat 0
        (fun t ↦ expNegInvGlue (1 - 100 * (err1Eigs r - t) ^ 2) * Real.exp 1)]
    simp_rw [sub_neg_eq_add]
  · intro Ω _ P _ Z hmeas hrad
    have hae_sq : ∀ᵐ ω ∂P, ∀ k : Fin 4, (Z ω k 0) ^ 2 = 1 :=
      ae_all_iff.mpr fun k ↦ hrad k 0
    have hpt_lower : ∀ (z : Fin 4 → ℝ), (∀ k : Fin 4, z k ^ 2 = 1) →
        (740 / 1000 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun r : Fin 4 ↦
            |kidHistogramEst 1 (g r) 1000000 1 err1Mat (Matrix.of fun k _ ↦ z k) 0 -
              h0 (err1Eigs r)|) := fun z hz ↦ by
      have hz_abs : ∀ k : Fin 4, |z k| = 1 := fun k ↦ by
        rcases sq_eq_one_iff.mp (hz k) with hk | hk <;> simp [hk]
      obtain ⟨r, hr_gap⟩ := walsh_sign_max_lower z hz
      let Qp : ℝ[X] := korovkinChebyshevPoly 1000000 (g r)
      have hQ_err : ∀ s : Fin 4,
          |Qp.eval (err1Eigs s) - g r (err1Eigs s)| ≤ 1440 / 1000000 := by
        intro s
        have hs_mem : err1Eigs s ∈ Set.Icc (-1 : ℝ) 1 := by
          fin_cases s <;> norm_num [err1Eigs]
        rw [abs_sub_comm]
        exact (abs_sub_korovkinChebyshevPoly_eval_le (by norm_num)
          (fun x _ y _ ↦ hg_lip r x y) (by norm_num : 1 ≤ 1000000) hs_mem).trans_eq
          (by norm_num)
      have hkid_expand :
          kidHistogramEst 1 (g r) 1000000 1 err1Mat (Matrix.of fun k _ ↦ z k) 0 =
            ∑ s : Fin 4, Qp.eval (err1Eigs s) *
              (walshQ4 0 s * z 0 * ∑ k : Fin 4, walshQ4 s k * z k) := by
        rw [kidHistogramEst_def, one_div_one, one_mul, kidKPMDiagEst_def,
          hutchinsonDiagMatrixEst_apply, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one,
          hutchinsonDiagSample_def, aeval_err1Mat]
        simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        rw [Finset.mul_sum]
        calc ∑ x : Fin 4, z 0 * ((∑ x_1 : Fin 4,
                walshQ4 0 x_1 * Qp.eval (err1Eigs x_1) * walshQ4 x_1 x) * z x)
            = ∑ x : Fin 4, ∑ s : Fin 4,
                Qp.eval (err1Eigs s) * (walshQ4 0 s * z 0 * (walshQ4 s x * z x)) :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ ↦ by ring
          _ = ∑ s : Fin 4, ∑ x : Fin 4,
                Qp.eval (err1Eigs s) * (walshQ4 0 s * z 0 * (walshQ4 s x * z x)) :=
              Finset.sum_comm
          _ = ∑ s : Fin 4, Qp.eval (err1Eigs s) *
                (walshQ4 0 s * z 0 * ∑ k : Fin 4, walshQ4 s k * z k) :=
              Finset.sum_congr rfl fun s _ ↦ by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hideal_expand :
          (1 / 4 : ℝ) * z 0 * ∑ k : Fin 4, (2 * walshQ4 r k) * z k =
            ∑ s : Fin 4, g r (err1Eigs s) *
              (walshQ4 0 s * z 0 * ∑ k : Fin 4, walshQ4 s k * z k) := by
        simp only [hg_val r, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        have hw0r : walshQ4 0 r = 1 / 2 := by fin_cases r <;> simp [walshQ4]
        rw [hw0r, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hfactor_bd : ∀ s : Fin 4,
          |walshQ4 0 s * z 0 * ∑ k : Fin 4, walshQ4 s k * z k| ≤ 1 := fun s ↦ by
        have hw0s : |walshQ4 0 s| = 1 / 2 := by fin_cases s <;> norm_num [walshQ4]
        have hsum_bd : |∑ k : Fin 4, walshQ4 s k * z k| ≤ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∀ k : Fin 4, |walshQ4 s k * z k| = 1 / 2 := fun k ↦ by
            rw [abs_mul, hz_abs k, mul_one]
            fin_cases s <;> fin_cases k <;> norm_num [walshQ4]
          simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
        rw [abs_mul, abs_mul, hw0s, hz_abs 0, mul_one]
        nlinarith
      have hdiff_est :
          |kidHistogramEst 1 (g r) 1000000 1 err1Mat (Matrix.of fun k _ ↦ z k) 0 -
              ((1 / 4 : ℝ) * z 0 * ∑ k : Fin 4, (2 * walshQ4 r k) * z k)| ≤
            5760 / 1000000 := by
        rw [hkid_expand, hideal_expand, ← Finset.sum_sub_distrib]
        simp_rw [← sub_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ s : Fin 4, |(Qp.eval (err1Eigs s) - g r (err1Eigs s)) *
                (walshQ4 0 s * z 0 * ∑ k : Fin 4, walshQ4 s k * z k)|
            ≤ ∑ _s : Fin 4, (1440 / 1000000 : ℝ) * 1 := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hQ_err s) (hfactor_bd s) (abs_nonneg _) (by norm_num)
          _ = 5760 / 1000000 := by norm_num
      have hh0_val : h0 (err1Eigs r) = 1 / 4 := err1_h0_eval_eigs r
      have htri := abs_sub_le
        ((1 / 4 : ℝ) * z 0 * ∑ k : Fin 4, (2 * walshQ4 r k) * z k)
        (kidHistogramEst 1 (g r) 1000000 1 err1Mat (Matrix.of fun k _ ↦ z k) 0)
        (h0 (err1Eigs r))
      rw [hh0_val] at htri
      have hr_le : (740 / 1000 : ℝ) ≤
          |kidHistogramEst 1 (g r) 1000000 1 err1Mat (Matrix.of fun k _ ↦ z k) 0 -
            (1 / 4 : ℝ)| := by
        rw [abs_sub_comm] at hdiff_est
        linarith
      exact (hr_le.trans_eq (by rw [hh0_val])).trans
        (Finset.le_sup' (fun r' : Fin 4 ↦
          |kidHistogramEst 1 (g r') 1000000 1 err1Mat (Matrix.of fun k _ ↦ z k) 0 -
            h0 (err1Eigs r')|) (Finset.mem_univ r))
    let F : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun r : Fin 4 ↦ |kidHistogramEst 1 (g r) 1000000 1 err1Mat (Z ω) 0 - h0 (err1Eigs r)|)
    have hF_meas : Measurable F := by
      refine measurable_finset_sup' Finset.univ_nonempty _ fun r _ ↦ ?_
      simp only [kidHistogramEst_def, one_div_one, one_mul, kidKPMDiagEst_def,
        hutchinsonDiagMatrixEst_apply, Nat.cast_one, inv_one, Fin.sum_univ_one,
        hutchinsonDiagSample_def, Matrix.mulVec, dotProduct]
      exact continuous_abs.measurable.comp
        (((hmeas 0 0).mul
          (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hmeas k 0))).sub
          measurable_const)
    have hF_bd : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖F ω‖ ≤ C := by
      let B : Fin 4 → ℝ := fun r ↦
        (∑ k : Fin 4, |(Polynomial.aeval err1Mat (korovkinChebyshevPoly 1000000 (g r))) 0 k|) +
          |h0 (err1Eigs r)|
      refine ⟨Finset.univ.sup' Finset.univ_nonempty B, ?_⟩
      filter_upwards [hae_sq] with ω hω
      have hω_abs : ∀ k : Fin 4, |Z ω k 0| = 1 := fun k ↦ by
        rcases sq_eq_one_iff.mp (hω k) with hk | hk <;> simp [hk]
      have hF_nn : 0 ≤ F ω := by
        dsimp only [F]
        exact le_trans (abs_nonneg _)
          (Finset.le_sup' (fun r : Fin 4 ↦
            |kidHistogramEst 1 (g r) 1000000 1 err1Mat (Z ω) 0 - h0 (err1Eigs r)|)
            (Finset.mem_univ (0 : Fin 4)))
      rw [Real.norm_of_nonneg hF_nn]
      refine Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ ?_
      have hterm :
          |kidHistogramEst 1 (g r) 1000000 1 err1Mat (Z ω) 0 - h0 (err1Eigs r)| ≤ B r := by
        dsimp only [B]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        simp only [kidHistogramEst_def, one_div_one, one_mul, kidKPMDiagEst_def,
          hutchinsonDiagMatrixEst_apply, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one,
          hutchinsonDiagSample_def, Matrix.mulVec, dotProduct, abs_mul, hω_abs 0, one_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, hω_abs k, mul_one])
      exact hterm.trans (Finset.le_sup' B (Finset.mem_univ r))
    obtain ⟨C, hFC⟩ := hF_bd
    have hF_int : Integrable F P := Integrable.of_bound hF_meas.aestronglyMeasurable C hFC
    have hae_lower : ∀ᵐ ω ∂P, (740 / 1000 : ℝ) ≤ F ω := by
      filter_upwards [hae_sq] with ω hω
      have hZ_eq : Matrix.of (fun k (_ : Fin 1) ↦ Z ω k 0) = Z ω := by
        ext k s; fin_cases s; rfl
      simpa only [F, hZ_eq] using hpt_lower (fun k ↦ Z ω k 0) hω
    have hE_lower : (740 / 1000 : ℝ) ≤ ∫ ω, F ω ∂P := by
      have hm := integral_mono_ae (integrable_const _) hF_int hae_lower
      simpa only [integral_const, probReal_univ, one_smul] using hm
    have hrhs_lt : (1 / 1 : ℝ) * (6 * (30 : ℝ) / (1000000 : ℝ) +
        2 * 1 / (Real.pi * Real.sqrt (1 : ℝ))) < 740 / 1000 := by
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hdiv : 2 / Real.pi < 2 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
      norm_num at *; linarith
    exact hrhs_lt.trans_le hE_lower

end Eq416Counterexample

end Papers.arxiv_2502_07558
