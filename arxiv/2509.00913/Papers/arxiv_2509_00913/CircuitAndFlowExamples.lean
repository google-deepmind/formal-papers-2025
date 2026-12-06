module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v1), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2509_00913.NetworkLinearSystems
public import Papers.arxiv_2509_00913.AllQubitFixing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Circuit and Traffic-Flow Network Examples (Sections S.3 and VII.1)

Formalizes Section S.3 (`gblsp3.png`) and the four 4-vertex IonQ circuits of Section VII.1 of Shetty
et al. (`arXiv:2509.00913v1`), under standard Lean axioms.

* **Example 1**: `ex1Network`, explicit `4 × 4` Laplacian, Kirchhoff equations
  (`main.tex:1113-1116`), sum-zero check, resistances `3/4`, `1`.
* **Example 2**: `ex2Digraph`, `8 × 8` Hermitian dilation of sparsity `2`, `ex2ArcEquiv`, matrix
  `B`, flow equations (`main.tex:1156-1159`), balance, and dilation lift.
* **Section VII.1 Circuits 1–4**: `circuit1Network`, `circuit2Graph`/`circuit2Network`,
  `circuit3Network`, `circuit4Network`, with Laplacians, sparsities (`3,4,3,4`), and resistances.
-/

public section

namespace Papers.arxiv_2509_00913

open ElectricalNetwork SimpleGraph
open scoped Matrix

private lemma laplacianMatrix_fin4_apply (N : ResistorNetwork (Fin 4)) (i j : Fin 4) :
    N.laplacianMatrix i j =
      if i = j then
        N.conductance i 0 + N.conductance i 1 + N.conductance i 2 + N.conductance i 3
      else -N.conductance i j := by
  rw [ResistorNetwork.laplacianMatrix_apply, Fin.sum_univ_four, add_assoc, add_assoc]

private lemma mulVec_fin4_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) (i : Fin 4) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 + M i 3 * v 3 := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, add_assoc, add_assoc]

private lemma unitDemand_eq_ite {s t : Fin 4} (hst : s ≠ t) (i : Fin 4) :
    unitDemand s t i = if i = s then 1 else if i = t then -1 else 0 := by
  by_cases his : i = s
  · subst his; simp [unitDemand_apply_left hst]
  · by_cases hit : i = t
    · subst hit; simp [unitDemand_apply_right hst, his]
    · simp [unitDemand_apply_of_ne his hit, his, hit]

private lemma mpEff_fin4_eq (N : ResistorNetwork (Fin 4)) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : N.laplacianMatrix = L) {s t : Fin 4} (hst : s ≠ t) (u : Fin 4 → ℝ) {d : ℝ}
    (hu : ∀ i : Fin 4, L i 0 * u 0 + L i 1 * u 1 + L i 2 * u 2 + L i 3 * u 3 =
      if i = s then 1 else if i = t then -1 else 0)
    (hd : u s - u t = d) : N.mpEffectiveResistance s t = d := by
  have hmul : N.laplacianMatrix.mulVec u = unitDemand s t := by
    ext i; rw [hL, mulVec_fin4_apply, unitDemand_eq_ite hst]; exact hu i
  rw [mpEffectiveResistance_eq_sub_of_laplacianMatrix_mulVec N hmul, hd]

private lemma matrixSparsity_eq_of_intCast (M : Matrix (Fin 4) (Fin 4) ℝ)
    (Z : Fin 4 → Fin 4 → ℤ) (hM : ∀ i j, M i j = (Z i j : ℝ)) {k : ℕ}
    (hk : (Finset.univ.sup fun i : Fin 4 ↦
      (Finset.univ.filter fun j : Fin 4 ↦ Z i j ≠ 0).card) = k) :
    matrixSparsity M = k := by
  rw [matrixSparsity_def, ← hk]; congr 1; ext i; classical
  rw [rowNonzeros_def]; congr 1; ext j; simp [hM i j]

/-! ### 1. Section S.3 Example 1: Four-Cycle Electrical Resistor Network -/

/-- The 4-cycle resistor network on `0, 1, 2, 3 : Fin 4` (`v₁, v₂, v₃, v₄`) with conductances
`w₁₂, w₂₃, w₃₄, w₄₁` around the cycle (`gblsp3.png` left panel). -/
@[expose, nolint defsWithUnderscore] def ex1Network (w₁₂ w₂₃ w₃₄ w₄₁ : ℝ) (hw₁₂ : 0 ≤ w₁₂)
    (hw₂₃ : 0 ≤ w₂₃) (hw₃₄ : 0 ≤ w₃₄) (hw₄₁ : 0 ≤ w₄₁) : ResistorNetwork (Fin 4) where
  conductance
    | 0, 1 | 1, 0 => w₁₂
    | 1, 2 | 2, 1 => w₂₃
    | 2, 3 | 3, 2 => w₃₄
    | 3, 0 | 0, 3 => w₄₁
    | _, _ => 0
  conductance_nonneg i j := by fin_cases i <;> fin_cases j <;> first | exact le_rfl | assumption
  conductance_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  conductance_self i := by fin_cases i <;> rfl

/-- Explicit `4 × 4` Laplacian matrix of `ex1Network`. -/
theorem ex1Network_laplacianMatrix_eq (w₁₂ w₂₃ w₃₄ w₄₁ : ℝ)
    (hw₁₂ : 0 ≤ w₁₂) (hw₂₃ : 0 ≤ w₂₃) (hw₃₄ : 0 ≤ w₃₄) (hw₄₁ : 0 ≤ w₄₁) :
    (ex1Network w₁₂ w₂₃ w₃₄ w₄₁ hw₁₂ hw₂₃ hw₃₄ hw₄₁).laplacianMatrix =
      ![![w₁₂ + w₄₁, -w₁₂, 0, -w₄₁], ![-w₁₂, w₁₂ + w₂₃, -w₂₃, 0],
        ![0, -w₂₃, w₂₃ + w₃₄, -w₃₄], ![-w₄₁, 0, -w₃₄, w₃₄ + w₄₁]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rw [laplacianMatrix_fin4_apply] <;> simp [ex1Network]; ring

/-- Equivalence between `L *ᵥ u = I` and the Kirchhoff equations (`main.tex:1113-1116`). -/
theorem ex1Network_laplacianMatrix_mulVec_iff (w₁₂ w₂₃ w₃₄ w₄₁ : ℝ)
    (hw₁₂ : 0 ≤ w₁₂) (hw₂₃ : 0 ≤ w₂₃) (hw₃₄ : 0 ≤ w₃₄) (hw₄₁ : 0 ≤ w₄₁)
    (u I : Fin 4 → ℝ) :
    (ex1Network w₁₂ w₂₃ w₃₄ w₄₁ hw₁₂ hw₂₃ hw₃₄ hw₄₁).laplacianMatrix *ᵥ u = I ↔
      (w₁₂ + w₄₁) * u 0 - w₁₂ * u 1 - w₄₁ * u 3 = I 0 ∧
      (w₁₂ + w₂₃) * u 1 - w₂₃ * u 2 - w₁₂ * u 0 = I 1 ∧
      (w₃₄ + w₂₃) * u 2 - w₃₄ * u 3 - w₂₃ * u 1 = I 2 ∧
      (w₄₁ + w₃₄) * u 3 - w₄₁ * u 0 - w₃₄ * u 2 = I 3 := by
  constructor
  · intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
    have h2 := congrFun h 2; have h3 := congrFun h 3
    rw [mulVec_fin4_apply, ex1Network_laplacianMatrix_eq] at h0 h1 h2 h3
    simp at h0 h1 h2 h3; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩; ext i
    rw [mulVec_fin4_apply, ex1Network_laplacianMatrix_eq]; fin_cases i <;> simp <;> linarith

/-- Current conservation compatibility `I 0 + I 1 + I 2 + I 3 = 0` on `ex1Network`. -/
theorem ex1Network_current_sum_eq_zero (w₁₂ w₂₃ w₃₄ w₄₁ : ℝ)
    (hw₁₂ : 0 ≤ w₁₂) (hw₂₃ : 0 ≤ w₂₃) (hw₃₄ : 0 ≤ w₃₄) (hw₄₁ : 0 ≤ w₄₁)
    {u I : Fin 4 → ℝ}
    (h : (ex1Network w₁₂ w₂₃ w₃₄ w₄₁ hw₁₂ hw₂₃ hw₃₄ hw₄₁).laplacianMatrix *ᵥ u = I) :
    I 0 + I 1 + I 2 + I 3 = 0 := by
  simpa [Fin.sum_univ_four, add_assoc] using
    sum_eq_zero_of_resistorNetwork_laplacianMatrix_mulVec_eq
      (ex1Network w₁₂ w₂₃ w₃₄ w₄₁ hw₁₂ hw₂₃ hw₃₄ hw₄₁) h

/-- Unit-weight `ex1Network` equals `(cycleGraph 4).resistorNetwork 1`. -/
theorem ex1Network_uniform_eq :
    ex1Network 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one =
      (cycleGraph 4).resistorNetwork 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> first
    | (rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos (by decide)]; simp [ex1Network])
    | (rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 (by decide)]; simp [ex1Network])

/-- Effective resistance between `0` and `1` of the unit 4-cycle is `3 / 4`. -/
theorem ex1Network_uniform_mpEffectiveResistance_0_1 :
    (ex1Network 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one).mpEffectiveResistance
      0 1 = 3 / 4 :=
  mpEff_fin4_eq _ _ (ex1Network_laplacianMatrix_eq 1 1 1 1 _ _ _ _) (by decide)
    ![3 / 4, 0, 1 / 4, 1 / 2] (fun i ↦ by fin_cases i <;> simp <;> norm_num) (by norm_num)

/-- Effective resistance between `0` and `2` of the unit 4-cycle is `1`. -/
theorem ex1Network_uniform_mpEffectiveResistance_0_2 :
    (ex1Network 1 1 1 1 zero_le_one zero_le_one zero_le_one zero_le_one).mpEffectiveResistance
      0 2 = 1 :=
  mpEff_fin4_eq _ _ (ex1Network_laplacianMatrix_eq 1 1 1 1 _ _ _ _) (by decide)
    ![1, 1 / 2, 0, 1 / 2] (fun i ↦ by fin_cases i <;> simp <;> norm_num) (by norm_num)

/-- Effective resistances `(cycleGraph 4).effectiveResistance 1 0 1 = 3 / 4` and `0 2 = 1`. -/
theorem cycleGraph_four_effectiveResistance :
    (cycleGraph 4).effectiveResistance 1 0 1 = 3 / 4 ∧
      (cycleGraph 4).effectiveResistance 1 0 2 = 1 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  refine ⟨?_, ?_⟩
  · rw [← laplacianEffectiveResistance_simpleGraph (hconn.preconnected 0 1),
      simpleGraph_lapMatrix_eq_resistorNetwork, ← ex1Network_uniform_eq,
      laplacianEffectiveResistance_resistorNetwork, ex1Network_uniform_mpEffectiveResistance_0_1]
  · rw [← laplacianEffectiveResistance_simpleGraph (hconn.preconnected 0 2),
      simpleGraph_lapMatrix_eq_resistorNetwork, ← ex1Network_uniform_eq,
      laplacianEffectiveResistance_resistorNetwork, ex1Network_uniform_mpEffectiveResistance_0_2]

/-! ### 2. Section S.3 Example 2: Directed Traffic-Flow 4-Cycle -/

/-- Directed 4-cycle `0 → 1 → 2 → 3 → 0` (`gblsp3.png` right panel). -/
@[expose, nolint defsWithUnderscore] def ex2Digraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)

@[simp]
theorem ex2Digraph_adj (u v : Fin 4) :
    ex2Digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) :=
  Iff.rfl

@[nolint defsWithUnderscore]
instance instDecidableRelEx2DigraphAdj : DecidableRel ex2Digraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)))

/-- `ex2Digraph` is oriented (asymmetric). -/
theorem ex2Digraph_isOriented : ex2Digraph.IsOriented := by
  rw [Digraph.isOriented_iff]; intro u v huv hvu; fin_cases u <;> fin_cases v <;> simp_all

/-- `ex2Digraph` is nonempty (`ex2Digraph ≠ ⊥`). -/
theorem ex2Digraph_ne_bot : ex2Digraph ≠ ⊥ := fun h ↦
  ((h ▸ (by simp : ex2Digraph.Adj 0 1)) : (⊥ : Digraph (Fin 4)).Adj 0 1)

/-- `ex2Digraph` is an orientation of `cycleGraph 4`. -/
theorem ex2Digraph_isOrientationOf_cycleGraph : ex2Digraph.IsOrientationOf (cycleGraph 4) := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨by ext u v; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false,
    not_and]; fin_cases u <;> fin_cases v <;> decide, ?_⟩
  ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
    SimpleGraph.cycleGraph_adj, ex2Digraph_adj]; fin_cases u <;> fin_cases v <;> decide

/-- Every vertex of `ex2Digraph` has in-degree `1`. -/
theorem ex2Digraph_inDegree (v : Fin 4) : ex2Digraph.inDegree v = 1 := by
  rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide

/-- Every vertex of `ex2Digraph` has out-degree `1`. -/
theorem ex2Digraph_outDegree (v : Fin 4) : ex2Digraph.outDegree v = 1 := by
  rw [Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide

/-- `ex2Digraph` has `4` directed arcs. -/
theorem ex2Digraph_arcCount : ex2Digraph.arcCount = 4 := by
  rw [Digraph.arcCount_eq_card_filter]; decide

/-- `ex2Digraph` has neither sources nor sinks. -/
theorem ex2Digraph_hasNoSourceOrSink : HasNoSourceOrSink ex2Digraph := by
  rw [hasNoSourceOrSink_iff]; intro v
  rw [ex2Digraph_inDegree, ex2Digraph_outDegree]; exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

/-- The Hermitian block dilation of `digraphArcIncMatrix ℝ ex2Digraph` has system size `8`. -/
theorem ex2Digraph_systemSize_blockDilation :
    systemSize (Matrix.blockDilation (digraphArcIncMatrix ℝ ex2Digraph)) = 8 := by
  rw [systemSize_blockDilation_digraphArcIncMatrix, Fintype.card_fin, ex2Digraph_arcCount]

/-- The Hermitian block dilation of `digraphArcIncMatrix ℝ ex2Digraph` has sparsity `2`. -/
theorem ex2Digraph_matrixSparsity_blockDilation :
    matrixSparsity (Matrix.blockDilation (digraphArcIncMatrix ℝ ex2Digraph)) = 2 := by
  rw [matrixSparsity_blockDilation_digraphArcIncMatrix ex2Digraph_isOriented ex2Digraph_ne_bot]
  suffices hsup : (Finset.univ.sup fun v : Fin 4 ↦
      ex2Digraph.inDegree v + ex2Digraph.outDegree v) = 2 by rw [hsup]; norm_num
  simp only [ex2Digraph_inDegree, ex2Digraph_outDegree]; decide

/-- Indexing `0 ↦ (0,1), 1 ↦ (1,2), 2 ↦ (2,3), 3 ↦ (3,0)` for flows `y₁..y₄`. -/
@[expose, nolint defsWithUnderscore] def ex2ArcEquiv : Fin 4 ≃ DigraphArc ex2Digraph where
  toFun
    | 0 => ⟨(0, 1), by simp⟩
    | 1 => ⟨(1, 2), by simp⟩
    | 2 => ⟨(2, 3), by simp⟩
    | 3 => ⟨(3, 0), by simp⟩
  invFun e := e.1.1
  left_inv i := by fin_cases i <;> rfl
  right_inv e := by
    rcases e with ⟨⟨u, v⟩, huv⟩; fin_cases u <;> fin_cases v <;> simp at huv <;> rfl

@[simp] theorem ex2ArcEquiv_zero : ex2ArcEquiv 0 = ⟨(0, 1), by simp⟩ := rfl
@[simp] theorem ex2ArcEquiv_one : ex2ArcEquiv 1 = ⟨(1, 2), by simp⟩ := rfl
@[simp] theorem ex2ArcEquiv_two : ex2ArcEquiv 2 = ⟨(2, 3), by simp⟩ := rfl
@[simp] theorem ex2ArcEquiv_three : ex2ArcEquiv 3 = ⟨(3, 0), by simp⟩ := rfl

/-- Explicit `4 × 4` incidence matrix `B` from `main.tex:1165-1170`. -/
@[expose, nolint defsWithUnderscore] def ex2IncMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-1, 0, 0, 1], ![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1]]

/-- Definitional expansion of `ex2IncMatrix`. -/
theorem ex2IncMatrix_def :
    ex2IncMatrix = ![![-1, 0, 0, 1], ![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1]] := rfl

/-- Reindexing `digraphArcIncMatrix ℝ ex2Digraph` by `ex2ArcEquiv` yields `B`. -/
theorem digraphArcIncMatrix_ex2Digraph_submatrix_eq :
    (digraphArcIncMatrix ℝ ex2Digraph).submatrix id ex2ArcEquiv =
      ![![-1, 0, 0, 1], ![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1]] := by
  ext i j
  rw [Matrix.submatrix_apply, id_eq,
    digraphArcIncMatrix_apply_of_isLoopless ℝ ex2Digraph_isOriented.isLoopless]
  fin_cases i <;> fin_cases j <;> simp

/-- Identification of `ex2IncMatrix` with the reindexed `digraphArcIncMatrix ℝ ex2Digraph`. -/
theorem ex2IncMatrix_eq_submatrix :
    ex2IncMatrix = (digraphArcIncMatrix ℝ ex2Digraph).submatrix id ex2ArcEquiv :=
  digraphArcIncMatrix_ex2Digraph_submatrix_eq.symm

/-- `B *ᵥ y = ![-c₁, c₂, c₃, -c₄]` iff the four flow equations (`main.tex:1156-1159`). -/
theorem ex2IncMatrix_mulVec_iff (y : Fin 4 → ℝ) (c₁ c₂ c₃ c₄ : ℝ) :
    ex2IncMatrix *ᵥ y = ![-c₁, c₂, c₃, -c₄] ↔
      y 3 - y 0 = -c₁ ∧ -y 1 + y 0 = c₂ ∧ -y 2 + y 1 = c₃ ∧ -y 3 + y 2 = -c₄ := by
  constructor
  · intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
    have h2 := congrFun h 2; have h3 := congrFun h 3
    rw [mulVec_fin4_apply, ex2IncMatrix_def] at h0 h1 h2 h3
    simp at h0 h1 h2 h3; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩; ext i
    rw [mulVec_fin4_apply, ex2IncMatrix_def]; fin_cases i <;> simp <;> linarith

/-- Global inflow/outflow balance `c₁ + c₄ = c₂ + c₃` for any solvable flow vector `y` of `B`. -/
theorem ex2IncMatrix_flow_balance {y : Fin 4 → ℝ} {c₁ c₂ c₃ c₄ : ℝ}
    (h : ex2IncMatrix *ᵥ y = ![-c₁, c₂, c₃, -c₄]) : c₁ + c₄ = c₂ + c₃ := by
  rw [ex2IncMatrix_mulVec_iff] at h; linarith

/-- Lift of `B *ᵥ y = ![-c₁, c₂, c₃, -c₄]` to `Matrix.blockDilation` (`main.tex:1186-1197`). -/
theorem ex2IncMatrix_blockDilation_mulVec_iff (y : Fin 4 → ℝ) (c₁ c₂ c₃ c₄ : ℝ) :
    (Matrix.blockDilation ex2IncMatrix).mulVec (Sum.elim 0 y) =
        Sum.elim ![-c₁, c₂, c₃, -c₄] 0 ↔
      y 3 - y 0 = -c₁ ∧ -y 1 + y 0 = c₂ ∧ -y 2 + y 1 = c₃ ∧ -y 3 + y 2 = -c₄ := by
  rw [blockDilation_mulVec_elim_iff, ex2IncMatrix_mulVec_iff]

/-- Equivalent Hermitian block-dilation system directly on `digraphArcIncMatrix ℝ ex2Digraph`. -/
theorem digraphArcIncMatrix_ex2Digraph_blockDilation_mulVec_iff
    (y : Fin 4 → ℝ) (c₁ c₂ c₃ c₄ : ℝ) :
    (Matrix.blockDilation (digraphArcIncMatrix ℝ ex2Digraph)).mulVec
        (Sum.elim 0 (y ∘ ex2ArcEquiv.symm)) = Sum.elim ![-c₁, c₂, c₃, -c₄] 0 ↔
      y 3 - y 0 = -c₁ ∧ -y 1 + y 0 = c₂ ∧ -y 2 + y 1 = c₃ ∧ -y 3 + y 2 = -c₄ := by
  rw [blockDilation_mulVec_elim_iff, ← ex2IncMatrix_mulVec_iff, ex2IncMatrix_eq_submatrix]
  suffices hmul : (digraphArcIncMatrix ℝ ex2Digraph).mulVec (y ∘ ex2ArcEquiv.symm) =
      ((digraphArcIncMatrix ℝ ex2Digraph).submatrix id ex2ArcEquiv).mulVec y by rw [hmul]
  ext i; simp only [Matrix.mulVec_apply_eq_sum, Matrix.submatrix_apply, id_eq,
    Function.comp_apply]; exact Fintype.sum_equiv ex2ArcEquiv.symm _ _ fun e ↦ by simp

/-! ### 3. Section VII.1: Hardware Circuits 1–4 -/

/-- **Circuit 1 (`square-1.png`)**: unit conductances on `(0, 1), (0, 2), (1, 3), (2, 3)`. -/
@[expose, nolint defsWithUnderscore] def circuit1Network : ResistorNetwork (Fin 4) where
  conductance
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => 1
    | _, _ => 0
  conductance_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  conductance_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  conductance_self i := by fin_cases i <;> rfl

/-- Exact `4 × 4` Laplacian matrix of Circuit 1 (`square-1.png`). -/
theorem circuit1Network_laplacianMatrix_eq :
    circuit1Network.laplacianMatrix =
      ![![2, -1, -1, 0], ![-1, 2, 0, -1], ![-1, 0, 2, -1], ![0, -1, -1, 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rw [laplacianMatrix_fin4_apply] <;>
    simp [circuit1Network] <;> norm_num

/-- Circuit 1 has Laplacian sparsity `3`. -/
theorem circuit1Network_matrixSparsity :
    matrixSparsity circuit1Network.laplacianMatrix = 3 :=
  matrixSparsity_eq_of_intCast _
    ![![2, -1, -1, 0], ![-1, 2, 0, -1], ![-1, 0, 2, -1], ![0, -1, -1, 2]]
    (fun i j ↦ by rw [circuit1Network_laplacianMatrix_eq]; fin_cases i <;> fin_cases j <;> simp)
    (by decide)

/-- Effective resistance between `0` and `1` in Circuit 1 is `3 / 4`. -/
theorem circuit1Network_mpEffectiveResistance :
    circuit1Network.mpEffectiveResistance 0 1 = 3 / 4 :=
  mpEff_fin4_eq circuit1Network _ circuit1Network_laplacianMatrix_eq (by decide)
    ![3 / 4, 0, 1 / 2, 1 / 4] (fun i ↦ by fin_cases i <;> simp <;> norm_num) (by norm_num)

/-- `laplacianEffectiveResistance` of Circuit 1 between `0` and `1` is `3 / 4`. -/
theorem circuit1Network_laplacianEffectiveResistance :
    laplacianEffectiveResistance circuit1Network.laplacianMatrix 0 1 = 3 / 4 := by
  rw [laplacianEffectiveResistance_resistorNetwork, circuit1Network_mpEffectiveResistance]

/-- **Circuit 2 (`triangle-1.png`) graph**: edges `(0, 1), (1, 2), (1, 3), (2, 3)`. -/
@[expose, nolint defsWithUnderscore] def circuit2Graph : SimpleGraph (Fin 4) where
  Adj u v :=
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∨ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∨
    ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) ∨ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun u v h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

@[simp]
theorem circuit2Graph_adj (u v : Fin 4) :
    circuit2Graph.Adj u v ↔
      ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∨ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∨
      ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) ∨ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) :=
  Iff.rfl

@[nolint defsWithUnderscore]
instance instDecidableRelCircuit2GraphAdj : DecidableRel circuit2Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∨ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∨
     ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) ∨ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))))

/-- **Circuit 2 (`triangle-1.png`)**: `circuit2Graph.resistorNetwork 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def circuit2Network : ResistorNetwork (Fin 4) :=
  circuit2Graph.resistorNetwork 1

/-- Definitional expansion of `circuit2Network`. -/
theorem circuit2Network_def : circuit2Network = circuit2Graph.resistorNetwork 1 := rfl

/-- Exact `4 × 4` Laplacian matrix of Circuit 2 (`triangle-1.png`). -/
theorem circuit2Network_laplacianMatrix_eq :
    circuit2Network.laplacianMatrix =
      ![![1, -1, 0, 0], ![-1, 3, -1, -1], ![0, -1, 2, -1], ![0, -1, -1, 2]] := by
  have hdeg : circuit2Graph.degree 0 = 1 ∧ circuit2Graph.degree 1 = 3 ∧
      circuit2Graph.degree 2 = 2 ∧ circuit2Graph.degree 3 = 2 := by decide
  rw [circuit2Network_def, ← simpleGraph_lapMatrix_eq_resistorNetwork,
    simpleGraph_lapMatrix_eq_degMatrix_sub_adjMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [simpleGraph_degMatrix_apply, hdeg]

/-- Circuit 2 has Laplacian sparsity `4`. -/
theorem circuit2Network_matrixSparsity :
    matrixSparsity circuit2Network.laplacianMatrix = 4 := by
  have hne : circuit2Graph ≠ ⊥ := fun h ↦
    ((h ▸ (by simp : circuit2Graph.Adj 0 1)) : (⊥ : SimpleGraph (Fin 4)).Adj 0 1)
  rw [circuit2Network_def, ← simpleGraph_lapMatrix_eq_resistorNetwork,
    matrixSparsity_lapMatrix_simpleGraph_of_ne_bot circuit2Graph hne]; decide

/-- Effective resistance between `0` and `2` in Circuit 2 is `5 / 3`. -/
theorem circuit2Network_mpEffectiveResistance :
    circuit2Network.mpEffectiveResistance 0 2 = 5 / 3 :=
  mpEff_fin4_eq circuit2Network _ circuit2Network_laplacianMatrix_eq (by decide)
    ![5 / 3, 2 / 3, 0, 1 / 3] (fun i ↦ by fin_cases i <;> simp <;> norm_num) (by norm_num)

/-- Effective resistance `5 / 3` for Circuit 2 via `laplacianEffectiveResistance` and graph. -/
theorem circuit2Network_laplacianEffectiveResistance :
    laplacianEffectiveResistance circuit2Network.laplacianMatrix 0 2 = 5 / 3 ∧
      circuit2Graph.effectiveResistance 1 0 2 = 5 / 3 := by
  have hreach : circuit2Graph.Reachable 0 2 :=
    (by simp : circuit2Graph.Adj 0 1).reachable.trans (by simp : circuit2Graph.Adj 1 2).reachable
  have hmp : laplacianEffectiveResistance circuit2Network.laplacianMatrix 0 2 = 5 / 3 := by
    rw [laplacianEffectiveResistance_resistorNetwork, circuit2Network_mpEffectiveResistance]
  rw [← laplacianEffectiveResistance_simpleGraph hreach,
    simpleGraph_lapMatrix_eq_resistorNetwork, ← circuit2Network_def]
  exact ⟨hmp, hmp⟩

/-- **Circuit 3 (`square-2.png`)**: conductances `2` on `(0,1),(2,3)` ($r = 0.5\,\Omega$) and
`4` on `(0,2),(1,3)` ($r = 0.25\,\Omega$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def circuit3Network : ResistorNetwork (Fin 4) where
  conductance
    | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 2
    | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 4
    | _, _ => 0
  conductance_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  conductance_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  conductance_self i := by fin_cases i <;> rfl

/-- Exact `4 × 4` Laplacian matrix of Circuit 3 (`square-2.png`). -/
theorem circuit3Network_laplacianMatrix_eq :
    circuit3Network.laplacianMatrix =
      ![![6, -2, -4, 0], ![-2, 6, 0, -4], ![-4, 0, 6, -2], ![0, -4, -2, 6]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rw [laplacianMatrix_fin4_apply] <;>
    simp [circuit3Network] <;> norm_num

/-- Circuit 3 has Laplacian sparsity `3`. -/
theorem circuit3Network_matrixSparsity :
    matrixSparsity circuit3Network.laplacianMatrix = 3 :=
  matrixSparsity_eq_of_intCast _
    ![![6, -2, -4, 0], ![-2, 6, 0, -4], ![-4, 0, 6, -2], ![0, -4, -2, 6]]
    (fun i j ↦ by rw [circuit3Network_laplacianMatrix_eq]; fin_cases i <;> fin_cases j <;> simp)
    (by decide)

/-- Effective resistance between `0` and `1` in Circuit 3 is `1 / 3`. -/
theorem circuit3Network_mpEffectiveResistance :
    circuit3Network.mpEffectiveResistance 0 1 = 1 / 3 :=
  mpEff_fin4_eq circuit3Network _ circuit3Network_laplacianMatrix_eq (by decide)
    ![1 / 3, 0, 1 / 4, 1 / 12] (fun i ↦ by fin_cases i <;> simp <;> norm_num) (by norm_num)

/-- `laplacianEffectiveResistance` of Circuit 3 between `0` and `1` is `1 / 3`. -/
theorem circuit3Network_laplacianEffectiveResistance :
    laplacianEffectiveResistance circuit3Network.laplacianMatrix 0 1 = 1 / 3 := by
  rw [laplacianEffectiveResistance_resistorNetwork, circuit3Network_mpEffectiveResistance]

/-- **Circuit 4 (`wheatstone-1.png`)**: conductances `2` on `(0,1),(0,2),(1,3),(2,3)`
($r = 0.5\,\Omega$) and `1` on `(0,3)` ($r = 1\,\Omega$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def circuit4Network : ResistorNetwork (Fin 4) where
  conductance
    | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => 2
    | 0, 3 | 3, 0 => 1
    | _, _ => 0
  conductance_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  conductance_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  conductance_self i := by fin_cases i <;> rfl

/-- Exact `4 × 4` Laplacian matrix of Circuit 4 (`wheatstone-1.png`). -/
theorem circuit4Network_laplacianMatrix_eq :
    circuit4Network.laplacianMatrix =
      ![![5, -2, -2, -1], ![-2, 4, 0, -2], ![-2, 0, 4, -2], ![-1, -2, -2, 5]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rw [laplacianMatrix_fin4_apply] <;>
    simp [circuit4Network] <;> norm_num

/-- Circuit 4 has Laplacian sparsity `4`. -/
theorem circuit4Network_matrixSparsity :
    matrixSparsity circuit4Network.laplacianMatrix = 4 :=
  matrixSparsity_eq_of_intCast _
    ![![5, -2, -2, -1], ![-2, 4, 0, -2], ![-2, 0, 4, -2], ![-1, -2, -2, 5]]
    (fun i j ↦ by rw [circuit4Network_laplacianMatrix_eq]; fin_cases i <;> fin_cases j <;> simp)
    (by decide)

/-- Effective resistance between `0` and `3` in Circuit 4 is `1 / 3`. -/
theorem circuit4Network_mpEffectiveResistance :
    circuit4Network.mpEffectiveResistance 0 3 = 1 / 3 :=
  mpEff_fin4_eq circuit4Network _ circuit4Network_laplacianMatrix_eq (by decide)
    ![1 / 3, 1 / 6, 1 / 6, 0] (fun i ↦ by fin_cases i <;> simp <;> norm_num) (by norm_num)

/-- `laplacianEffectiveResistance` of Circuit 4 between `0` and `3` is `1 / 3`. -/
theorem circuit4Network_laplacianEffectiveResistance :
    laplacianEffectiveResistance circuit4Network.laplacianMatrix 0 3 = 1 / 3 := by
  rw [laplacianEffectiveResistance_resistorNetwork, circuit4Network_mpEffectiveResistance]

end Papers.arxiv_2509_00913

end
