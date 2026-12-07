module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel, "Network
   connectivity analysis via shortest paths", arXiv:2509.03230 (v2),
   https://arxiv.org/abs/2509.03230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03230.PathMatrices

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global $K$-Efficiency, Global $K$-Connectivity, and Connectivity Centralities

This module formalizes Section 1.5 equations and Section 3 of Silvia Noschese and Lothar
Reichel, *"Network
connectivity analysis via shortest paths"* (`arXiv:2509.03230v2`):

1. **Global $K$-efficiency $e^{(K)}_{\mathcal{G}}$ and global $K$-connectivity
   $c^{(K)}_{\mathcal{G}}$**:
   reciprocal path length `invLength : ℕ∞ → ℝ` identifying `1 / ∞` with `0`, global
   $K$-efficiency `globalKEfficiency`, global efficiency `globalEfficiency`, global
   $K$-connectivity `globalKConnectivity`, and global
   connectivity `globalConnectivity`.
2. **Harmonic and connectivity $K_{\rm out}$- / $K_{\rm in}$-centralities**:
   `harmonicCentrality`, `harmonicKOutCentrality`, `harmonicKInCentrality`,
   `connectivityKOutCentrality`, `connectivityKInCentrality`,
   `connectivityOutCentrality`, `connectivityInCentrality`, and the
   $\hat{h}^{K_{\rm out}}$- and $\hat{h}^{K_{\rm in}}$-centers.
3. **Edge $K$-connectivity centrality $\hat{h}_{i,j}^{(K)}$, monotonicity, and symmetry**:
   `edgeKConnectivityCentrality`, `edgeConnectivityCentrality`, complete proofs
   of Propositions `\label{ineq_e}`, and
   `\label{ineq_c}`, and symmetry lemmas for undirected graphs (`D.IsSymmetric`).

## Main declarations

- `invLength`, `globalKEfficiency`, `globalEfficiency`, `globalKConnectivity`,
  `globalConnectivity`
- `harmonicCentrality`, `harmonicCentrality_def`,
  `harmonicCentrality_eq_harmonicKOutCentrality`, `globalEfficiency_eq_sum_harmonicCentrality`
- `harmonicKOutCentrality`, `harmonicKInCentrality`, `prop_ineq_e`
- `connectivityKOutCentrality`, `connectivityKInCentrality`,
  `connectivityOutCentrality`, `connectivityInCentrality`,
  `connectivityOneOutCentrality_eq_outDegree`, `connectivityOneInCentrality_eq_inDegree`,
  `prop_ineq_hi_out`, `prop_ineq_hi_in`
- `connectivityKOutCenter`, `connectivityKInCenter`
- `edgeKConnectivityCentrality`, `edgeConnectivityCentrality`, `prop_ineq_he`
- `prop_eq_c`, `prop_ineq_c`
- `reverse_eq_of_isSymmetric`, `edist_symm_of_isSymmetric`, `dist_symm_of_isSymmetric`,
  `kPathLength_symm_of_isSymmetric`, `pathLength_symm_of_isSymmetric`,
  `walkCount_symm_of_isSymmetric`, `kPathCounter_symm_of_isSymmetric`,
  `pathCounter_symm_of_isSymmetric`, `harmonicKOutCentrality_eq_in_of_isSymmetric`,
  `connectivityKOutCentrality_eq_in_of_isSymmetric`,
  `connectivityOutCentrality_eq_in_of_isSymmetric`,
  `edgeKConnectivityCentrality_symm_of_isSymmetric`,
  `edgeConnectivityCentrality_symm_of_isSymmetric`

## Source correspondence

- `paperR5_after_galley_proof.tex` (`arXiv:2509.03230v2`):
  - `\label{e_G}`, `\label{ckG}` (lines 234–262):
    `globalEfficiency`, `globalKEfficiency`, `globalConnectivity`, `globalKConnectivity`.
  - `\label{s3}` (lines 415–432): `harmonicCentrality`, `harmonicKOutCentrality`,
    `harmonicKInCentrality`, `globalEfficiency_eq_sum_harmonicCentrality`,
    `globalKEfficiency_eq_sum_harmonicKOut`, `globalKEfficiency_eq_sum_harmonicKIn`.
  - `\label{ineq_e}` (lines 436–444): `globalKEfficiency_mono`, `prop_ineq_e`.
  - `\label{sh_out}`, `\label{sh_in}` (lines 458–476): `connectivityKOutCentrality`,
    `connectivityKInCentrality`, `connectivityOutCentrality`, `connectivityInCentrality`.
  - `\label{ineq_hi}` (lines 478–486): `connectivityOneOutCentrality_eq_outDegree`,
    `connectivityOneInCentrality_eq_inDegree`, `prop_ineq_hi_out`, `prop_ineq_hi_in`.
  - `\label{esh}` (lines 509–521): `edgeKConnectivityCentrality`, `edgeConnectivityCentrality`.
  - `\label{ineq_he}` (lines 523–530): `prop_ineq_he`.
  - `\label{eq_c}` (lines 539–545): `prop_eq_c`.
  - `\label{ineq_c}` (lines 552–559): `prop_ineq_c`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix

namespace Papers.arxiv_2509_03230

/-! ### Reciprocal Geodesic Lengths and Global Measures -/

section GlobalMeasures

/-- Reciprocal length in `ℝ`, identifying `1 / ∞` (`⊤`) with `0`. -/
noncomputable def invLength : ℕ∞ → ℝ
  | ⊤ => 0
  | (q : ℕ) => 1 / (q : ℝ)

@[simp] theorem invLength_top : invLength ⊤ = 0 := rfl

@[simp] theorem invLength_natCast (q : ℕ) : invLength (q : ℕ) = 1 / (q : ℝ) := rfl

@[simp] theorem invLength_zero : invLength 0 = 0 := by
  change 1 / ((0 : ℕ) : ℝ) = 0
  simp

@[simp] theorem invLength_one : invLength 1 = 1 := by
  change 1 / ((1 : ℕ) : ℝ) = 1
  simp

theorem invLength_nonneg (x : ℕ∞) : 0 ≤ invLength x := by
  cases x with
  | top => exact le_rfl
  | coe q => exact one_div_nonneg.mpr (Nat.cast_nonneg q)

/-- On lengths `≥ 1`, `invLength` is antitone (`1 ≤ x ≤ y → invLength y ≤ invLength x`). -/
theorem invLength_anti_of_one_le {x y : ℕ∞} (hx : 1 ≤ x) (hxy : x ≤ y) :
    invLength y ≤ invLength x := by
  cases y with
  | top => exact invLength_nonneg x
  | coe q₂ =>
    cases x with
    | top => exact absurd hxy (not_le_of_gt (ENat.natCast_lt_top q₂))
    | coe q₁ =>
      simp only [invLength_natCast]
      have hq1 : 1 ≤ q₁ := Nat.cast_le.mp hx
      have hq12 : q₁ ≤ q₂ := Nat.cast_le.mp hxy
      have hpos1 : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (by omega)
      exact one_div_le_one_div_of_le hpos1 (Nat.cast_le.mpr hq12)

/-- Normalization factor `1 / (|V| * (|V| - 1))` is always nonnegative. -/
theorem normFactor_nonneg (V : Type*) [Fintype V] :
    0 ≤ 1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rcases le_or_gt (Fintype.card V) 1 with hcard | hcard
  · have h01 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  · refine one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) ?_)
    have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
    linarith

/-- For `i ≠ j`, `1 ≤ kPathLength D K i j`. -/
theorem one_le_kPathLength_of_ne {V : Type*} (D : Digraph V) (K : ℕ) {i j : V} (hij : i ≠ j) :
    1 ≤ kPathLength D K i j := by
  rw [kPathLength_def]
  split_ifs with h
  · exact Order.one_le_iff_pos.mpr (D.edist_pos_of_ne hij)
  · exact le_top

section FiniteDigraphMeasures

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Global $K$-efficiency $e^{(K)}_{\mathcal{G}}$. -/
noncomputable def globalKEfficiency (D : Digraph V) (K : ℕ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
    ∑ i : V, ∑ j ∈ Finset.univ.erase i, invLength (kPathLength D K i j)

/-- Global efficiency $e_{\mathcal{G}} = e^{(n-1)}_{\mathcal{G}}$. -/
noncomputable def globalEfficiency (D : Digraph V) : ℝ :=
  globalKEfficiency D (Fintype.card V - 1)

/-- Global $K$-connectivity $c^{(K)}_{\mathcal{G}}$. -/
noncomputable def globalKConnectivity (D : Digraph V) (K : ℕ) : ℝ :=
  (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
    ∑ i : V, ∑ j ∈ Finset.univ.erase i,
      (kPathCounter D K i j : ℝ) * invLength (kPathLength D K i j)

/-- Global connectivity $c_{\mathcal{G}} = c^{(n-1)}_{\mathcal{G}}$. -/
noncomputable def globalConnectivity (D : Digraph V) : ℝ :=
  globalKConnectivity D (Fintype.card V - 1)

/-- Harmonic centrality $h_i = \sum_{j \neq i} 1 / \ell_{ij}$ of node `i`
(Section 3, line 416). -/
noncomputable def harmonicCentrality (D : Digraph V) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, invLength (pathLength D i j)

/-- Definitional unfolding of `harmonicCentrality`. -/
lemma harmonicCentrality_def (D : Digraph V) (i : V) :
    harmonicCentrality D i = ∑ j ∈ Finset.univ.erase i, invLength (pathLength D i j) :=
  rfl

/-- Harmonic $K_{\rm out}$-centrality $h_i^{K_{\rm out}}$ (Section 3, line 427). -/
noncomputable def harmonicKOutCentrality (D : Digraph V) (K : ℕ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, invLength (kPathLength D K i j)

/-- Harmonic $K_{\rm in}$-centrality $h_i^{K_{\rm in}}$ (Section 3, line 428). -/
noncomputable def harmonicKInCentrality (D : Digraph V) (K : ℕ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, invLength (kPathLength D K j i)

/-- Harmonic centrality equals harmonic $(n - 1)_{\rm out}$-centrality. -/
theorem harmonicCentrality_eq_harmonicKOutCentrality (D : Digraph V) (i : V) :
    harmonicCentrality D i = harmonicKOutCentrality D (Fintype.card V - 1) i :=
  rfl

/-- Global efficiency expressed via harmonic centralities (`\label{e_G}`, line 416). -/
theorem globalEfficiency_eq_sum_harmonicCentrality (D : Digraph V) :
    globalEfficiency D =
      (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
        ∑ i : V, harmonicCentrality D i :=
  rfl

/-- Global $K$-efficiency expressed via harmonic $K_{\rm out}$-centralities (line 430). -/
theorem globalKEfficiency_eq_sum_harmonicKOut (D : Digraph V) (K : ℕ) :
    globalKEfficiency D K =
      (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
        ∑ i : V, harmonicKOutCentrality D K i :=
  rfl

/-- Global $K$-efficiency expressed via harmonic $K_{\rm in}$-centralities (line 431). -/
theorem globalKEfficiency_eq_sum_harmonicKIn (D : Digraph V) (K : ℕ) :
    globalKEfficiency D K =
      (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
        ∑ i : V, harmonicKInCentrality D K i := by
  simp only [globalKEfficiency, harmonicKInCentrality, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    kPathLength_self, invLength_zero, sub_zero]
  congr 1
  rw [Finset.sum_comm]

/-- Global $K$-efficiency is monotone nondecreasing in `K` (`K₁ ≤ K₂`). -/
theorem globalKEfficiency_mono (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    globalKEfficiency D K₁ ≤ globalKEfficiency D K₂ := by
  refine mul_le_mul_of_nonneg_left ?_ (normFactor_nonneg V)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  exact invLength_anti_of_one_le (one_le_kPathLength_of_ne D K₂ hij) (kPathLength_anti D hK i j)

/-- **Proposition 5**: for `1 ≤ K ≤ n - 1`,
`e^{(1)}_{\mathcal{G}} ≤ e^{(K)}_{\mathcal{G}} ≤ e^{(n-1)}_{\mathcal{G}} = e_{\mathcal{G}}`. -/
theorem prop_ineq_e (D : Digraph V) {K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ Fintype.card V - 1) :
    globalKEfficiency D 1 ≤ globalKEfficiency D K ∧
      globalKEfficiency D K ≤ globalEfficiency D :=
  ⟨globalKEfficiency_mono D hK1, globalKEfficiency_mono D hKn⟩

end FiniteDigraphMeasures

end GlobalMeasures

/-! ### Connectivity Centralities and Edge $K$-Connectivity Centrality -/

section ConnectivityCentralities

/-- Each summand `(kPathCounter D K i j : ℝ) * invLength (kPathLength D K i j)` is monotone in
`K`. -/
theorem kPathRatio_mono {V : Type*} [Fintype V] (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (i j : V) :
    (kPathCounter D K₁ i j : ℝ) * invLength (kPathLength D K₁ i j) ≤
      (kPathCounter D K₂ i j : ℝ) * invLength (kPathLength D K₂ i j) := by
  by_cases h1 : D.edist i j ≤ (K₁ : ℕ∞)
  · have h2 : D.edist i j ≤ (K₂ : ℕ∞) := h1.trans (Nat.cast_le.mpr hK)
    rw [kPathCounter_of_le h1, kPathCounter_of_le h2, kPathLength_of_le h1, kPathLength_of_le h2]
  · rw [kPathCounter_of_gt (lt_of_not_ge h1), Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (invLength_nonneg _)

section FiniteCentralities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Definition 1**: connectivity $K_{\rm out}$-centrality
$\hat{h}_i^{K_{\rm out}}$ of node `i`. -/
noncomputable def connectivityKOutCentrality (D : Digraph V) (K : ℕ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (kPathCounter D K i j : ℝ) * invLength (kPathLength D K i j)

/-- **Definition 2**: connectivity $K_{\rm in}$-centrality
$\hat{h}_i^{K_{\rm in}}$ of node `i`. -/
noncomputable def connectivityKInCentrality (D : Digraph V) (K : ℕ) (i : V) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (kPathCounter D K j i : ℝ) * invLength (kPathLength D K j i)

/-- Connectivity out-centrality $\hat{h}_i^{\rm out} = \hat{h}_i^{(n-1)_{\rm out}}$ of node `i`. -/
noncomputable def connectivityOutCentrality (D : Digraph V) (i : V) : ℝ :=
  connectivityKOutCentrality D (Fintype.card V - 1) i

/-- Connectivity in-centrality $\hat{h}_i^{\rm in} = \hat{h}_i^{(n-1)_{\rm in}}$ of node `i`. -/
noncomputable def connectivityInCentrality (D : Digraph V) (i : V) : ℝ :=
  connectivityKInCentrality D (Fintype.card V - 1) i

/-- Connectivity $K_{\rm out}$-centrality is monotone nondecreasing in `K`. -/
theorem connectivityKOutCentrality_mono (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i : V) :
    connectivityKOutCentrality D K₁ i ≤ connectivityKOutCentrality D K₂ i := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact kPathRatio_mono D hK i j

/-- Connectivity $K_{\rm in}$-centrality is monotone nondecreasing in `K`. -/
theorem connectivityKInCentrality_mono (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i : V) :
    connectivityKInCentrality D K₁ i ≤ connectivityKInCentrality D K₂ i := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact kPathRatio_mono D hK j i

/-- For `K = 1` in a loopless digraph, $\hat{h}_i^{1_{\rm out}} = \mathrm{deg}_i^{\mathrm{out}}$
(proof of Proposition `\label{ineq_hi}`, line 489). -/
theorem connectivityOneOutCentrality_eq_outDegree {D : Digraph V} (hD : D.IsLoopless) (i : V) :
    connectivityKOutCentrality D 1 i = (D.outDegree i : ℝ) := by
  classical
  rw [connectivityKOutCentrality, D.outDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [hD.not_adj_self i, ↓reduceIte, Nat.cast_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  by_cases hadj : D.Adj i j
  · have h1 := prop_fnnz_of_adj hij hadj le_rfl
    rw [h1.1, h1.2]
    simp [hadj]
  · have hgt : (1 : ℕ∞) < D.edist i j := by
      by_contra hle
      push Not at hle
      have h1 : D.edist i j = 1 :=
        le_antisymm hle (Order.one_le_iff_pos.mpr (D.edist_pos_of_ne hij))
      exact hadj (D.edist_eq_one_iff.mp h1).1
    rw [kPathCounter_of_gt hgt, kPathLength_of_gt hgt]
    simp [hadj]

/-- For `K = 1` in a loopless digraph, $\hat{h}_i^{1_{\rm in}} = \mathrm{deg}_i^{\mathrm{in}}$
(proof of Proposition `\label{ineq_hi}`, line 490). -/
theorem connectivityOneInCentrality_eq_inDegree {D : Digraph V} (hD : D.IsLoopless) (i : V) :
    connectivityKInCentrality D 1 i = (D.inDegree i : ℝ) := by
  classical
  rw [connectivityKInCentrality, D.inDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [hD.not_adj_self i, ↓reduceIte, Nat.cast_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  by_cases hadj : D.Adj j i
  · have h1 := prop_fnnz_of_adj hji hadj le_rfl
    rw [h1.1, h1.2]
    simp [hadj]
  · have hgt : (1 : ℕ∞) < D.edist j i := by
      by_contra hle
      push Not at hle
      have h1 : D.edist j i = 1 :=
        le_antisymm hle (Order.one_le_iff_pos.mpr (D.edist_pos_of_ne hji))
      exact hadj (D.edist_eq_one_iff.mp h1).1
    rw [kPathCounter_of_gt hgt, kPathLength_of_gt hgt]
    simp [hadj]

/-- **Proposition 6 (`\label{ineq_hi}`, out-centrality)**: for `1 ≤ K₁ ≤ K₂` in a loopless
digraph, `deg_i^{out} ≤ \hat{h}_i^{K₁_{out}} ≤ \hat{h}_i^{K₂_{out}}`. -/
theorem prop_ineq_hi_out {D : Digraph V} (hD : D.IsLoopless) {K₁ K₂ : ℕ} (hK1 : 1 ≤ K₁)
    (hK12 : K₁ ≤ K₂) (i : V) :
    (D.outDegree i : ℝ) ≤ connectivityKOutCentrality D K₁ i ∧
      connectivityKOutCentrality D K₁ i ≤ connectivityKOutCentrality D K₂ i := by
  rw [← connectivityOneOutCentrality_eq_outDegree hD i]
  exact ⟨connectivityKOutCentrality_mono D hK1 i, connectivityKOutCentrality_mono D hK12 i⟩

/-- **Proposition 6 (`\label{ineq_hi}`, in-centrality)**: for `1 ≤ K₁ ≤ K₂` in a loopless
digraph, `deg_i^{in} ≤ \hat{h}_i^{K₁_{in}} ≤ \hat{h}_i^{K₂_{in}}`. -/
theorem prop_ineq_hi_in {D : Digraph V} (hD : D.IsLoopless) {K₁ K₂ : ℕ} (hK1 : 1 ≤ K₁)
    (hK12 : K₁ ≤ K₂) (i : V) :
    (D.inDegree i : ℝ) ≤ connectivityKInCentrality D K₁ i ∧
      connectivityKInCentrality D K₁ i ≤ connectivityKInCentrality D K₂ i := by
  rw [← connectivityOneInCentrality_eq_inDegree hD i]
  exact ⟨connectivityKInCentrality_mono D hK1 i, connectivityKInCentrality_mono D hK12 i⟩

/-- The $\hat{h}^{K_{\rm out}}$-center of `D`: vertices with maximum connectivity
$K_{\rm out}$-centrality (Section 3, lines 494–497). -/
noncomputable def connectivityKOutCenter (D : Digraph V) (K : ℕ) : Set V :=
  {i : V | ∀ j : V, connectivityKOutCentrality D K j ≤ connectivityKOutCentrality D K i}

/-- The $\hat{h}^{K_{\rm in}}$-center of `D`: vertices with maximum connectivity
$K_{\rm in}$-centrality (Section 3, lines 494–497). -/
noncomputable def connectivityKInCenter (D : Digraph V) (K : ℕ) : Set V :=
  {i : V | ∀ j : V, connectivityKInCentrality D K j ≤ connectivityKInCentrality D K i}

/-- On any nonempty finite vertex set, the $\hat{h}^{K_{\rm out}}$-center is nonempty. -/
theorem connectivityKOutCenter_nonempty [Nonempty V] (D : Digraph V) (K : ℕ) :
    (connectivityKOutCenter D K).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (connectivityKOutCentrality D K)
    Finset.univ_nonempty
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- On any nonempty finite vertex set, the $\hat{h}^{K_{\rm in}}$-center is nonempty. -/
theorem connectivityKInCenter_nonempty [Nonempty V] (D : Digraph V) (K : ℕ) :
    (connectivityKInCenter D K).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (connectivityKInCentrality D K)
    Finset.univ_nonempty
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

/-- **Definition 3**: edge $K$-connectivity centrality
$\hat{h}_{i,j}^{(K)} = \hat{h}_i^{K_{\rm out}} \hat{h}_j^{K_{\rm in}}$. -/
noncomputable def edgeKConnectivityCentrality (D : Digraph V) (K : ℕ) (i j : V) : ℝ :=
  connectivityKOutCentrality D K i * connectivityKInCentrality D K j

/-- Edge connectivity centrality $\hat{h}_{i,j} = \hat{h}_{i,j}^{(n-1)}$ (line 519). -/
noncomputable def edgeConnectivityCentrality (D : Digraph V) (i j : V) : ℝ :=
  edgeKConnectivityCentrality D (Fintype.card V - 1) i j

/-- Edge $K$-connectivity centrality is monotone nondecreasing in `K`. -/
theorem edgeKConnectivityCentrality_mono (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i j : V) :
    edgeKConnectivityCentrality D K₁ i j ≤ edgeKConnectivityCentrality D K₂ i j := by
  have hnonneg_in : 0 ≤ connectivityKInCentrality D K₁ j :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (invLength_nonneg _)
  have hnonneg_out : 0 ≤ connectivityKOutCentrality D K₂ i :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (invLength_nonneg _)
  exact mul_le_mul (connectivityKOutCentrality_mono D hK i) (connectivityKInCentrality_mono D hK j)
    hnonneg_in hnonneg_out

/-- **Proposition 7**: for `1 ≤ K ≤ n - 1` in a loopless digraph,
`deg_i^{out} * deg_j^{in} = \hat{h}_{i,j}^{(1)} ≤ \hat{h}_{i,j}^{(K)} ≤ \hat{h}_{i,j}`. -/
theorem prop_ineq_he {D : Digraph V} (hD : D.IsLoopless) {K : ℕ} (hK1 : 1 ≤ K)
    (hKn : K ≤ Fintype.card V - 1) (i j : V) :
    (D.outDegree i : ℝ) * (D.inDegree j : ℝ) = edgeKConnectivityCentrality D 1 i j ∧
      edgeKConnectivityCentrality D 1 i j ≤ edgeKConnectivityCentrality D K i j ∧
      edgeKConnectivityCentrality D K i j ≤ edgeConnectivityCentrality D i j := by
  refine ⟨?_, edgeKConnectivityCentrality_mono D hK1 i j,
    edgeKConnectivityCentrality_mono D hKn i j⟩
  rw [edgeKConnectivityCentrality, connectivityOneOutCentrality_eq_outDegree hD i,
    connectivityOneInCentrality_eq_inDegree hD j]

/-- **Proposition 8**: global $K$-connectivity equals both the normalized sum of
connectivity $K_{\rm out}$-centralities and the normalized sum of connectivity
$K_{\rm in}$-centralities. -/
theorem prop_eq_c (D : Digraph V) (K : ℕ) :
    globalKConnectivity D K =
      (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
        ∑ i : V, connectivityKOutCentrality D K i ∧
    globalKConnectivity D K =
      (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
        ∑ i : V, connectivityKInCentrality D K i := by
  refine ⟨rfl, ?_⟩
  simp only [globalKConnectivity, connectivityKInCentrality,
    Finset.sum_erase_eq_sub (Finset.mem_univ _), kPathLength_self,
    invLength_zero, mul_zero, sub_zero]
  congr 1
  rw [Finset.sum_comm]

/-- For `K = 1` in a loopless digraph, `globalKConnectivity D 1 = m / (n * (n - 1))` where
`m = D.arcCount` and `n = Fintype.card V`. -/
theorem globalOneConnectivity_eq {D : Digraph V} (hD : D.IsLoopless) :
    globalKConnectivity D 1 =
      (D.arcCount : ℝ) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rw [(prop_eq_c D 1).1]
  have hsum : ∑ i : V, connectivityKOutCentrality D 1 i = (D.arcCount : ℝ) := by
    simp only [connectivityOneOutCentrality_eq_outDegree hD]
    rw [← Nat.cast_sum, D.sum_outDegree_eq_arcCount]
  rw [hsum]
  ring

/-- Global $K$-connectivity is monotone nondecreasing in `K`. -/
theorem globalKConnectivity_mono (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    globalKConnectivity D K₁ ≤ globalKConnectivity D K₂ := by
  refine mul_le_mul_of_nonneg_left ?_ (normFactor_nonneg V)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact kPathRatio_mono D hK i j

/-- **Proposition 9**: for `1 ≤ K ≤ n - 1` in a loopless digraph with
`m = D.arcCount` edges and `n = Fintype.card V` vertices,
`m / (n * (n - 1)) = c^{(1)}_{\mathcal{G}} ≤ c^{(K)}_{\mathcal{G}} ≤ c_{\mathcal{G}}`. -/
theorem prop_ineq_c {D : Digraph V} (hD : D.IsLoopless) {K : ℕ} (hK1 : 1 ≤ K)
    (hKn : K ≤ Fintype.card V - 1) :
    (D.arcCount : ℝ) / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) =
        globalKConnectivity D 1 ∧
      globalKConnectivity D 1 ≤ globalKConnectivity D K ∧
      globalKConnectivity D K ≤ globalConnectivity D :=
  ⟨(globalOneConnectivity_eq hD).symm, globalKConnectivity_mono D hK1,
    globalKConnectivity_mono D hKn⟩

end FiniteCentralities

end ConnectivityCentralities

/-! ### Symmetry Properties for Undirected Graphs (`D.IsSymmetric`) -/

section SymmetricDigraph

variable {V : Type*}

/-- A symmetric digraph is invariant under arc reversal (`D.reverse = D`). -/
theorem reverse_eq_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) : D.reverse = D :=
  Digraph.isSymmetric_iff_reverse_eq.mp hD

/-- Extended directed distance is symmetric in a symmetric digraph. -/
theorem edist_symm_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) (i j : V) :
    D.edist i j = D.edist j i := by
  calc D.edist i j = D.reverse.edist i j := by rw [reverse_eq_of_isSymmetric hD]
    _ = D.edist j i := D.edist_reverse i j

/-- Directed distance is symmetric in a symmetric digraph. -/
theorem dist_symm_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) (i j : V) :
    D.dist i j = D.dist j i := by
  rw [D.dist_def, D.dist_def, edist_symm_of_isSymmetric hD i j]

/-- The $K$-path length matrix $L^{(K)}$ is symmetric when `D` is symmetric. -/
theorem kPathLength_symm_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) (K : ℕ) (i j : V) :
    kPathLength D K i j = kPathLength D K j i := by
  rw [kPathLength_def, kPathLength_def, edist_symm_of_isSymmetric hD i j]

/-- The full path length matrix $L$ is symmetric when `D` is symmetric. -/
theorem pathLength_symm_of_isSymmetric [Fintype V] {D : Digraph V} (hD : D.IsSymmetric)
    (i j : V) :
    pathLength D i j = pathLength D j i :=
  kPathLength_symm_of_isSymmetric hD (Fintype.card V - 1) i j

/-- Walk counts of length `k` are symmetric in a symmetric finite digraph. -/
theorem walkCount_symm_of_isSymmetric [Fintype V] {D : Digraph V} (hD : D.IsSymmetric)
    (k : ℕ) (i j : V) :
    walkCount D k i j = walkCount D k j i := by
  classical
  have htrans : (D.adjMatrix ℕ)ᵀ = D.adjMatrix ℕ := by
    ext u v
    have hiff : D.Adj v u ↔ D.Adj u v := ⟨fun h ↦ hD h, fun h ↦ hD h⟩
    simp only [Matrix.transpose_apply, D.adjMatrix_apply, hiff]
  rw [walkCount_eq_adjMatrix_pow_nat, walkCount_eq_adjMatrix_pow_nat]
  have hpow : ((D.adjMatrix ℕ) ^ k)ᵀ = (D.adjMatrix ℕ) ^ k := by
    rw [Matrix.transpose_pow, htrans]
  calc ((D.adjMatrix ℕ) ^ k) i j = (((D.adjMatrix ℕ) ^ k)ᵀ) j i := rfl
    _ = ((D.adjMatrix ℕ) ^ k) j i := by rw [hpow]

/-- The $K$-path counter matrix $C^{(K)}$ is symmetric when `D` is symmetric. -/
theorem kPathCounter_symm_of_isSymmetric [Fintype V] {D : Digraph V} (hD : D.IsSymmetric)
    (K : ℕ) (i j : V) :
    kPathCounter D K i j = kPathCounter D K j i := by
  rw [kPathCounter_def, kPathCounter_def, edist_symm_of_isSymmetric hD i j,
    dist_symm_of_isSymmetric hD i j, walkCount_symm_of_isSymmetric hD (D.dist j i) i j]

/-- The full path counter matrix $C$ is symmetric when `D` is symmetric. -/
theorem pathCounter_symm_of_isSymmetric [Fintype V] {D : Digraph V} (hD : D.IsSymmetric)
    (i j : V) :
    pathCounter D i j = pathCounter D j i :=
  kPathCounter_symm_of_isSymmetric hD (Fintype.card V - 1) i j

/-- In a symmetric digraph, harmonic $K_{\rm out}$-centrality equals harmonic
$K_{\rm in}$-centrality. -/
theorem harmonicKOutCentrality_eq_in_of_isSymmetric [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) (K : ℕ) (i : V) :
    harmonicKOutCentrality D K i = harmonicKInCentrality D K i := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kPathLength_symm_of_isSymmetric hD K i j]

/-- In a symmetric digraph, connectivity $K_{\rm out}$-centrality equals connectivity
$K_{\rm in}$-centrality. -/
theorem connectivityKOutCentrality_eq_in_of_isSymmetric [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) (K : ℕ) (i : V) :
    connectivityKOutCentrality D K i = connectivityKInCentrality D K i := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kPathCounter_symm_of_isSymmetric hD K i j, kPathLength_symm_of_isSymmetric hD K i j]

/-- In a symmetric digraph, connectivity out-centrality equals connectivity in-centrality. -/
theorem connectivityOutCentrality_eq_in_of_isSymmetric [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) (i : V) :
    connectivityOutCentrality D i = connectivityInCentrality D i :=
  connectivityKOutCentrality_eq_in_of_isSymmetric hD (Fintype.card V - 1) i

/-- In a symmetric digraph, edge $K$-connectivity centrality is symmetric:
$\hat{h}_{i,j}^{(K)} = \hat{h}_{j,i}^{(K)}$. -/
theorem edgeKConnectivityCentrality_symm_of_isSymmetric [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) (K : ℕ) (i j : V) :
    edgeKConnectivityCentrality D K i j = edgeKConnectivityCentrality D K j i := by
  rw [edgeKConnectivityCentrality, edgeKConnectivityCentrality,
    connectivityKOutCentrality_eq_in_of_isSymmetric hD K i,
    ← connectivityKOutCentrality_eq_in_of_isSymmetric hD K j, mul_comm]

/-- In a symmetric digraph, edge connectivity centrality is symmetric:
$\hat{h}_{i,j} = \hat{h}_{j,i}$. -/
theorem edgeConnectivityCentrality_symm_of_isSymmetric [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) (i j : V) :
    edgeConnectivityCentrality D i j = edgeConnectivityCentrality D j i :=
  edgeKConnectivityCentrality_symm_of_isSymmetric hD (Fintype.card V - 1) i j

end SymmetricDigraph

end Papers.arxiv_2509_03230
