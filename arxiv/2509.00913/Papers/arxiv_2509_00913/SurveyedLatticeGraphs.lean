module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v4), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import PaperLib.Combinatorics.SpectralGraph.GabberGalil
public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2509_00913.NetworkLinearSystems

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Surveyed Deterministic Lattice, Grid, and Ring-of-Cliques Families (Section S.5.A.1)

Formalizes Section S.5.A.1 of Shetty et al. (`arXiv:2509.00913v4`) under standard Lean axioms:
`modifiedMggGraph`, `sudokuGraph`, `grid2dGraph`, `hexagonalLatticeGraph`,
`triangularLatticeGraph`, `ladderGraph`, `circularLadderGraph`, and `ringOfCliques`, together with
system-size counts, degree/sparsity bounds, connectivity, spectral-gap bounds, and $\kappa$
scalings.

## Main declarations

* `Papers.arxiv_2509_00913.two_le_maxLapEigenvalue_of_adj`,
  `Papers.arxiv_2509_00913.algebraicConnectivity_boxProd_le_right`,
  `Papers.arxiv_2509_00913.algebraicConnectivity_boxProd_le_left`:
  universal Rayleigh bounds for Laplacian eigenvalues and box products.
* `Papers.arxiv_2509_00913.modifiedMggGraph`,
  `Papers.arxiv_2509_00913.systemSize_lapMatrix_modifiedMggGraph`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_modifiedMggGraph_le`,
  `Papers.arxiv_2509_00913.algebraicConnectivity_modifiedMggGraph_ge`,
  `Papers.arxiv_2509_00913.modifiedMggGraph_connected`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_modifiedMggGraph_le`:
  modified Margulis–Gabber–Galil expander family (Section S.5.A.1 (2)).
* `Papers.arxiv_2509_00913.SudokuVertex`, `Papers.arxiv_2509_00913.sudokuGraph`,
  `Papers.arxiv_2509_00913.card_sudokuVertex`,
  `Papers.arxiv_2509_00913.isRegularOfDegree_sudokuGraph`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_sudokuGraph`:
  Sudoku graph family of order $N = n^4$ and sparsity $3n^2 - 2n$ (Section S.5.A.1 (3)).
* `Papers.arxiv_2509_00913.grid2dGraph`,
  `Papers.arxiv_2509_00913.grid2dGraph_eq_rectGridGraph`,
  `Papers.arxiv_2509_00913.systemSize_lapMatrix_grid2dGraph`,
  `Papers.arxiv_2509_00913.grid2dGraph_connected`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_grid2dGraph`,
  `Papers.arxiv_2509_00913.algebraicConnectivity_grid2dGraph_square`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_grid2dGraph_ge`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_grid2dGraph_square_ge`:
  rectangular and square 2D grid families (Section S.5.A.1 (4)).
* `Papers.arxiv_2509_00913.hexagonalLatticeGraph`,
  `Papers.arxiv_2509_00913.card_hexLatticeVertex`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_hexagonalLatticeGraph_le`,
  `Papers.arxiv_2509_00913.hexagonalLatticeGraph_connected`,
  `Papers.arxiv_2509_00913.triangularLatticeGraph`,
  `Papers.arxiv_2509_00913.card_triLatticeVertex`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_triangularLatticeGraph_le`,
  `Papers.arxiv_2509_00913.triangularLatticeGraph_connected`:
  hexagonal and triangular planar lattices (Section S.5.A.1 (5)–(6)).
* `Papers.arxiv_2509_00913.ladderGraph`,
  `Papers.arxiv_2509_00913.systemSize_lapMatrix_ladderGraph`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_ladderGraph`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_ladderGraph_ge`,
  `Papers.arxiv_2509_00913.circularLadderGraph`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_circularLadderGraph`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_circularLadderGraph_ge`,
  `Papers.arxiv_2509_00913.ringOfCliques`,
  `Papers.arxiv_2509_00913.systemSize_lapMatrix_ringOfCliques`,
  `Papers.arxiv_2509_00913.matrixSparsity_lapMatrix_ringOfCliques`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_ringOfCliques_ge`:
  1D ladder, circular ladder, and ring-of-cliques families (Section S.5.A.1 (11)–(13)).

## Source correspondence

* Section S.5.A.1 (items (2), (3), (4), (5), (6), (11), (12), (13)), Table II, and Table III.
-/

public section
open scoped Matrix
namespace Papers.arxiv_2509_00913
open SimpleGraph

/-! ### 1. Universal Spectral and Sparsity Helpers -/
section SpectralHelpers

/-- Any simple graph `G` with an edge `G.Adj u v` satisfies `2 ≤ G.maxLapEigenvalue`. -/
theorem two_le_maxLapEigenvalue_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) : 2 ≤ G.maxLapEigenvalue := by
  classical
  have hne : u ≠ v := G.ne_of_adj huv; let y : V → ℝ := Pi.single u 1 - Pi.single v 1
  have hyd : y ⬝ᵥ y = 2 := by
    have ht (x) : y x * y x = (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
      by_cases hu : x = u <;> by_cases hv : x = v <;> simp [y, hu, hv, hne, hne.symm]
    simp [dotProduct, ht, Finset.sum_add_distrib]; norm_num
  let g (x w : V) : ℝ := if G.Adj x w then (y x - y w) ^ 2 else 0
  have hsub : g u v + g v u ≤ ∑ x, ∑ w, g x w := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (s := {(u, v), (v, u)}) (t := Finset.univ)
      (f := fun p : V × V ↦ g p.1 p.2) (Finset.subset_univ _)
      fun _ _ _ ↦ by dsimp [g]; split_ifs <;> positivity
    rwa [Finset.sum_pair (show (u, v) ≠ (v, u) by simp [hne]), Fintype.sum_prod_type] at h1
  have hq : y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = (1 / 2 : ℝ) * ∑ x, ∑ w, g x w := by
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ y]; simp [g]; ring
  have h4 : (y u - y v) ^ 2 = 4 := by simp [y, hne, hne.symm]; norm_num
  have huv4 : g u v = 4 := by simp [g, huv, h4]
  have hvu4 : g v u = 4 := by simp [g, huv.symm, y, hne, hne.symm]; norm_num
  have hray := G.dotProduct_lapMatrix_mulVec_le_maxLapEigenvalue y
  rw [hyd] at hray
  linarith

private lemma rayleigh_eq_ac {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V → ℝ} (hv1 : ∑ x, v x ^ 2 = 1)
    (hveig : G.lapMatrix ℝ *ᵥ v = G.algebraicConnectivity • v) :
    ((1 / 2 : ℝ) * ∑ b₁, ∑ b₂, if G.Adj b₁ b₂ then (v b₁ - v b₂) ^ 2 else 0) =
      G.algebraicConnectivity := by
  have hq : ((1 / 2 : ℝ) * ∑ b₁, ∑ b₂, if G.Adj b₁ b₂ then (v b₁ - v b₂) ^ 2 else 0) =
      v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) := by
    rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ v]; ring
  have hvv : v ⬝ᵥ v = 1 := by simpa [dotProduct, sq] using hv1
  rw [hq, hveig, dotProduct_smul, smul_eq_mul, hvv, mul_one]

/-- Lifting a Fiedler eigenvector of `H` constantly across fibers gives
`(G □ H).algebraicConnectivity ≤ H.algebraicConnectivity`. -/
theorem algebraicConnectivity_boxProd_le_right {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nontrivial W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).algebraicConnectivity ≤ H.algebraicConnectivity := by
  classical
  obtain ⟨v, hv1, hv0, hveig⟩ := H.exists_unit_eigenvector_algebraicConnectivity
  let u : V × W → ℝ := fun p ↦ v p.2
  have hu1 : ∑ p, u p ^ 2 = (Fintype.card V : ℝ) := by rw [Fintype.sum_prod_type]; simp [u, hv1]
  have hu0 : ∑ p, u p = 0 := by rw [Fintype.sum_prod_type]; simp [u, hv0]
  have hin (a₁ : V) (b₁ : W) : (∑ a₂ : V, ∑ b₂ : W, if (G □ H).Adj (a₁, b₁) (a₂, b₂) then
      (u (a₁, b₁) - u (a₂, b₂)) ^ 2 else 0) =
      ∑ b₂ : W, if H.Adj b₁ b₂ then (v b₁ - v b₂) ^ 2 else 0 := by
    rw [Finset.sum_eq_single a₁ (fun a₂ _ hne ↦ Finset.sum_eq_zero fun b₂ _ ↦ by
      by_cases hb : b₁ = b₂ <;> simp [boxProd_adj, u, hne.symm, hb]) (by simp)]
    simp [boxProd_adj, u]
  have hle := (G □ H).algebraicConnectivity_mul_sum_sq_le hu0
  rw [hu1, show (1 / 2 : ℝ) * ∑ p, ∑ q, (if (G □ H).Adj p q then (u p - u q) ^ 2 else 0) =
      (Fintype.card V : ℝ) * H.algebraicConnectivity by
    simp_rw [Fintype.sum_prod_type, hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_left_comm, rayleigh_eq_ac H hv1 hveig], mul_comm (Fintype.card V : ℝ)] at hle
  exact le_of_mul_le_mul_right hle (Nat.cast_pos.mpr Fintype.card_pos)

/-- Symmetric box-product bound: `(G □ H).algebraicConnectivity ≤ G.algebraicConnectivity`. -/
theorem algebraicConnectivity_boxProd_le_left {V W : Type*} [Fintype V] [Fintype W]
    [Nontrivial V] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).algebraicConnectivity ≤ G.algebraicConnectivity :=
  (boxProdComm G H).algebraicConnectivity_eq ▸ algebraicConnectivity_boxProd_le_right H G

private lemma kappa_ge_of_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {u v : V} (hadj : G.Adj u v) {B : ℝ}
    (hac : G.algebraicConnectivity ≤ B) : 2 / B ≤ finiteConditionNumber (G.lapMatrix ℝ) := by
  have hnt : Nontrivial V := ⟨⟨u, v, G.ne_of_adj hadj⟩⟩
  rw [@finiteConditionNumber_lapMatrix_of_connected _ _ _ hnt G _ hG]
  exact div_le_div₀ (by linarith [two_le_maxLapEigenvalue_of_adj G hadj])
    (two_le_maxLapEigenvalue_of_adj G hadj)
    ((@algebraicConnectivity_pos_iff_connected _ _ hnt G).mpr hG) hac

private lemma sparsity_le_of_deg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    matrixSparsity (G.lapMatrix ℝ) ≤ d + 1 := by
  rw [matrixSparsity_le_iff]; intro v; rw [rowNonzeros_lapMatrix_simpleGraph]; split_ifs
  exacts [Nat.zero_le _, Nat.add_le_add_right (hd v) 1]

private lemma sparsity_eq_of_deg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) (v₀ : V) (hv₀ : G.degree v₀ = d)
    (hd1 : 1 ≤ d) : matrixSparsity (G.lapMatrix ℝ) = d + 1 :=
  le_antisymm (sparsity_le_of_deg G hd) (le_matrixSparsity_of_exists (G.lapMatrix ℝ) ⟨v₀, by
    rw [rowNonzeros_lapMatrix_simpleGraph, hv₀, ite_eq_right_iff.mpr fun h ↦ by omega]⟩)

private lemma deg_box_eq {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (K : SimpleGraph (V × W))
    (hK : K = G □ H) [DecidableRel K.Adj] (v : V × W) :
    K.degree v = G.degree v.1 + H.degree v.2 := by subst hK; convert degree_boxProd v

private lemma deg_le_of_list {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (f : V → α) (hf : Function.Injective f) (L : List α)
    (hL : ∀ w, G.Adj v w → f w ∈ L) : G.degree v ≤ L.length := by
  classical
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card_of_injOn f (fun w hw ↦ List.mem_toFinset.mpr
    (hL w ((G.mem_neighborFinset v w).mp hw))) fun _ _ _ _ h ↦ hf h).trans
    (List.toFinset_card_le L)

private lemma deg_path_le (m : ℕ) (x : Fin m) : (pathGraph m).degree x ≤ 2 :=
  deg_le_of_list _ x Fin.val Fin.val_injective [x.1 + 1, x.1 - 1] fun y hy ↦ by
    rw [pathGraph_adj] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma deg_path_one {m : ℕ} (hm : 3 ≤ m) : (pathGraph m).degree ⟨1, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, show (pathGraph m).neighborFinset ⟨1, by omega⟩ =
    {⟨0, by omega⟩, ⟨2, by omega⟩} by ext y; simp [pathGraph_adj, Fin.ext_iff]; omega,
    Finset.card_pair (by simp [Fin.ext_iff])]

private lemma deg_path_two (x : Fin 2) : (pathGraph 2).degree x = 1 := by
  rw [← card_neighborFinset_eq_degree, show (pathGraph 2).neighborFinset x = {1 - x} by
    ext y; fin_cases x <;> fin_cases y <;> simp [pathGraph_adj], Finset.card_singleton]

private lemma sin_div_le (n : ℕ) (hn : 0 < n) :
    4 * Real.sin (Real.pi / (2 * (n : ℝ))) ^ 2 ≤ Real.pi ^ 2 / (n : ℝ) ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  linarith [Real.sin_sq_le_sq (x := Real.pi / (2 * (n : ℝ))),
    show 4 * (Real.pi / (2 * (n : ℝ))) ^ 2 = Real.pi ^ 2 / (n : ℝ) ^ 2 by field_simp; ring]

private lemma cos_div_le (n : ℕ) (hn : 0 < n) :
    2 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) ≤ 4 * Real.pi ^ 2 / (n : ℝ) ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / (n : ℝ)) by ring, Real.cos_two_mul',
    Real.cos_sq']
  linarith [Real.sin_sq_le_sq (x := Real.pi / (n : ℝ)),
    show 4 * (Real.pi / (n : ℝ)) ^ 2 = 4 * Real.pi ^ 2 / (n : ℝ) ^ 2 by field_simp]

private lemma nt_fin {n : ℕ} (hn : 2 ≤ n) : Nontrivial (Fin n) :=
  ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
end SpectralHelpers

/-! ### 2. Modified Margulis–Gabber–Galil Graph (`S.5.A.1 (2)`) -/
section ModifiedMGG

/-- The modified Margulis–Gabber–Galil graph on `ZMod n × ZMod n` (Section S.5.A.1 (2)). -/
@[expose, nolint defsWithUnderscore]
def modifiedMggGraph (n : ℕ) : SimpleGraph (ZMod n × ZMod n) where
  Adj u v := u ≠ v ∧ ∃ i : Fin 8, ggPerm n i u = v
  symm := ⟨fun _ _ ⟨hne, i, hi⟩ ↦ ⟨hne.symm, ggInv i, by
    rw [ggPerm_ggInv, ← hi, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Adjacency characterization for `modifiedMggGraph`. -/
@[simp, grind =] theorem modifiedMggGraph_adj {n : ℕ} {u v : ZMod n × ZMod n} :
    (modifiedMggGraph n).Adj u v ↔ u ≠ v ∧ ∃ i : Fin 8, ggPerm n i u = v := Iff.rfl
/-- Decidable adjacency instance for `modifiedMggGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelModifiedMggGraphAdj (n : ℕ) : DecidableRel (modifiedMggGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ modifiedMggGraph_adj
/-- The system size of `modifiedMggGraph n` is $N = n^2$. -/
theorem systemSize_lapMatrix_modifiedMggGraph (n : ℕ) [NeZero n] :
    systemSize ((modifiedMggGraph n).lapMatrix ℝ) = n ^ 2 := by
  rw [systemSize_def, Fintype.card_prod, ZMod.card, sq]
/-- Every vertex of `modifiedMggGraph n` has degree at most `8`. -/
theorem degree_modifiedMggGraph_le (n : ℕ) [NeZero n] (u : ZMod n × ZMod n) :
    (modifiedMggGraph n).degree u ≤ 8 := by
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_le_card (s := (modifiedMggGraph n).neighborFinset u)
    (t := Finset.univ.image fun i : Fin 8 ↦ ggPerm n i u) fun v hv ↦ ?_).trans
    (Finset.card_image_le.trans (by simp))
  rw [mem_neighborFinset, modifiedMggGraph_adj] at hv
  exact Finset.mem_image.mpr ⟨hv.2.choose, Finset.mem_univ _, hv.2.choose_spec⟩
/-- The Laplacian matrix of `modifiedMggGraph n` has constant-bounded sparsity `≤ 9`. -/
theorem matrixSparsity_lapMatrix_modifiedMggGraph_le (n : ℕ) [NeZero n] :
    matrixSparsity ((modifiedMggGraph n).lapMatrix ℝ) ≤ 9 :=
  sparsity_le_of_deg _ (degree_modifiedMggGraph_le n)

private lemma mgg_nontrivial {n : ℕ} (hn : 2 ≤ n) : Nontrivial (ZMod n × ZMod n) :=
  have : Fact (1 < n) := ⟨by omega⟩
  ⟨⟨(0, 0), (1, 0), fun h ↦ one_ne_zero (congrArg Prod.fst h).symm⟩⟩

/-- Uniform spectral-gap lower bound `(1 / 200 : ℝ) ≤ (modifiedMggGraph n).algebraicConnectivity`
(`2 ≤ n`). -/
theorem algebraicConnectivity_modifiedMggGraph_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (1 / 200 : ℝ) ≤ (modifiedMggGraph n).algebraicConnectivity := by
  classical
  let G := modifiedMggGraph n
  obtain ⟨u, hu1, hu0, hueig⟩ :=
    @exists_unit_eigenvector_algebraicConnectivity _ _ (mgg_nontrivial hn) _ G _
  have hdot : ∑ p, u p * ∑ i : Fin 8, u (ggPerm n i p) ≤ 199 / 25 := by
    have h := ggOp_inner_abs_le (m := n) (f := fun p ↦ (u p : ℂ)) (by exact_mod_cast hu0)
    rw [show ∑ p, ‖(u p : ℂ)‖ ^ 2 = 1 by simpa [sq_abs] using hu1, mul_one,
      show (∑ p, star (u p : ℂ) * ggOp n (fun p ↦ (u p : ℂ)) p) =
        ((∑ p, u p * ∑ i : Fin 8, u (ggPerm n i p) : ℝ) : ℂ) by
        simp [ggOp_def, Complex.conj_ofReal], Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hexpand : ∑ p, ∑ i : Fin 8, (u p - u (ggPerm n i p)) ^ 2 =
      16 - 2 * ∑ p, u p * ∑ i : Fin 8, u (ggPerm n i p) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    linarith [show ∑ p, ∑ _i : Fin 8, u p ^ 2 = 8 by simp [← Finset.mul_sum, hu1],
      show ∑ p, ∑ i : Fin 8, u (ggPerm n i p) ^ 2 = 8 by
        rw [Finset.sum_comm]; simp [fun i ↦ (Equiv.sum_comp (ggPerm n i) (u · ^ 2)).trans hu1]]
  have hsum : ∑ p, ∑ i : Fin 8, (u p - u (ggPerm n i p)) ^ 2 ≤
      8 * ∑ p, ∑ q, if G.Adj p q then (u p - u q) ^ 2 else 0 := by
    rw [show (8 : ℝ) * ∑ p, ∑ q, (if G.Adj p q then (u p - u q) ^ 2 else 0) =
      ∑ p, ∑ _i : Fin 8, ∑ q, if G.Adj p q then (u p - u q) ^ 2 else 0 by simp [← Finset.mul_sum]]
    refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
    by_cases heq : p = ggPerm n i p
    · rw [← heq, sub_self, sq_eq_zero_iff.mpr rfl]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · exact (ite_eq_left_iff.mpr fun h ↦ absurd (show G.Adj p _ from ⟨heq, i, rfl⟩)
        h).symm.trans_le (Finset.single_le_sum (f := fun q ↦ if G.Adj p q then
          (u p - u q) ^ 2 else 0) (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ _))
  linarith [rayleigh_eq_ac G hu1 hueig]

/-- For `1 ≤ n`, `modifiedMggGraph n` is connected. -/
theorem modifiedMggGraph_connected {n : ℕ} (hn : 1 ≤ n) : (modifiedMggGraph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact { nonempty := ⟨0⟩, preconnected := fun x y ↦ by rw [Subsingleton.elim x y] }
  · exact (@algebraicConnectivity_pos_iff_connected _ _ (mgg_nontrivial hn2) _).mp
      (by linarith [algebraicConnectivity_modifiedMggGraph_ge hn2])

/-- Constant condition-number upper bound `κ ≤ 3200` for `modifiedMggGraph n` (`2 ≤ n`). -/
theorem finiteConditionNumber_lapMatrix_modifiedMggGraph_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    finiteConditionNumber ((modifiedMggGraph n).lapMatrix ℝ) ≤ 3200 := by
  rw [@finiteConditionNumber_lapMatrix_of_connected _ _ _ (mgg_nontrivial hn) _ _
    (modifiedMggGraph_connected (by omega))]
  exact (div_le_div₀ (by norm_num) ((maxLapEigenvalue_le_two_mul_of_forall_degree_le _
      (degree_modifiedMggGraph_le n)).trans_eq (by norm_num) :
        (modifiedMggGraph n).maxLapEigenvalue ≤ 16)
    (by norm_num) (algebraicConnectivity_modifiedMggGraph_ge hn)).trans_eq (by norm_num)
end ModifiedMGG

/-! ### 3. Sudoku Graph (`S.5.A.1 (3)`) -/
section SudokuGraph

/-- Vertex type of the Sudoku graph: `((boxRow, boxCol), (inRow, inCol))` (`N = n^4`). -/
@[nolint defsWithUnderscore] abbrev SudokuVertex (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)
/-- The Sudoku graph on `SudokuVertex n` (Section S.5.A.1 (3)). -/
@[expose, nolint defsWithUnderscore] def sudokuGraph (n : ℕ) : SimpleGraph (SudokuVertex n) where
  Adj u v := u ≠ v ∧
    (u.1 = v.1 ∨ (u.1.1 = v.1.1 ∧ u.2.1 = v.2.1) ∨ (u.1.2 = v.1.2 ∧ u.2.2 = v.2.2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rcases h with h1 | h1 | h1 <;> simp [h1]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Adjacency characterization for `sudokuGraph`. -/
@[simp, grind =] theorem sudokuGraph_adj {n : ℕ} {u v : SudokuVertex n} :
    (sudokuGraph n).Adj u v ↔ u ≠ v ∧
      (u.1 = v.1 ∨ (u.1.1 = v.1.1 ∧ u.2.1 = v.2.1) ∨ (u.1.2 = v.1.2 ∧ u.2.2 = v.2.2)) := Iff.rfl
/-- Decidable adjacency instance for `sudokuGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelSudokuGraphAdj (n : ℕ) : DecidableRel (sudokuGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ sudokuGraph_adj
/-- The vertex count of `sudokuGraph n` is $N = n^4$. -/
theorem card_sudokuVertex (n : ℕ) : Fintype.card (SudokuVertex n) = n ^ 4 := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- For `1 ≤ n`, `sudokuGraph n` is regular of degree `3 * n ^ 2 - 2 * n - 1` (`S.5.A.1 (3)`). -/
theorem isRegularOfDegree_sudokuGraph {n : ℕ} (hn : 1 ≤ n) :
    (sudokuGraph n).IsRegularOfDegree (3 * n ^ 2 - 2 * n - 1) := by
  rintro ⟨⟨ua, ub⟩, ⟨uc, ud⟩⟩; rw [← card_neighborFinset_eq_degree]
  let B := (Finset.univ.erase (uc, ud)).image fun q : Fin n × Fin n ↦ ((ua, ub), q)
  let R := ((Finset.univ.erase ub) ×ˢ Finset.univ).image fun p : Fin n × Fin n ↦
    ((ua, p.1), (uc, p.2))
  let C := ((Finset.univ.erase ua) ×ˢ Finset.univ).image fun p : Fin n × Fin n ↦
    ((p.1, ub), (p.2, ud))
  have hunion : (sudokuGraph n).neighborFinset ((ua, ub), (uc, ud)) = B ∪ (R ∪ C) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [mem_neighborFinset, sudokuGraph_adj, Finset.mem_union, Finset.mem_image,
      Finset.mem_product, Finset.mem_erase, Finset.mem_univ, ne_eq, Prod.ext_iff, Prod.exists,
      and_true, B, R, C]
    by_cases ha : a = ua <;> by_cases hb : b = ub <;> simp_all [eq_comm]
  have hrc : Disjoint R C :=
    Finset.disjoint_left.mpr fun ⟨⟨_, _⟩, _⟩ ↦ by simp [R, C, Prod.ext_iff]; tauto
  have hb : Disjoint B (R ∪ C) :=
    Finset.disjoint_left.mpr fun ⟨⟨_, _⟩, _⟩ ↦ by simp [B, R, C, Prod.ext_iff]; tauto
  have hcb : B.card = n ^ 2 - 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl,
      Finset.card_erase_of_mem (Finset.mem_univ _)]; simp [sq]
  have hcr : R.card = (n - 1) * n := by
    rw [Finset.card_image_of_injective _ fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl,
      Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hcc : C.card = (n - 1) * n := by
    rw [Finset.card_image_of_injective _ fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl,
      Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  rw [hunion, Finset.card_union_of_disjoint hb, Finset.card_union_of_disjoint hrc, hcb, hcr, hcc,
    Nat.sub_mul, one_mul, ← sq]
  have := Nat.le_self_pow two_ne_zero n; omega

/-- Exact Laplacian sparsity of `sudokuGraph n` for `2 ≤ n`: $s = 3n^2 - 2n$. -/
theorem matrixSparsity_lapMatrix_sudokuGraph {n : ℕ} (hn : 2 ≤ n) :
    matrixSparsity ((sudokuGraph n).lapMatrix ℝ) = 3 * n ^ 2 - 2 * n := by
  let z : Fin n := ⟨0, by omega⟩; have : Nonempty (SudokuVertex n) := ⟨((z, z), (z, z))⟩
  refine matrixSparsity_eq_of_const ((sudokuGraph n).lapMatrix ℝ) fun v ↦ ?_
  rw [rowNonzeros_lapMatrix_simpleGraph, isRegularOfDegree_sudokuGraph (by omega) v]
  have h2n : 2 * n ≤ n ^ 2 := by nlinarith
  rw [ite_eq_right_iff.mpr fun h ↦ by omega]; omega
end SudokuGraph

/-! ### 4. Grid 2d Graphs (`S.5.A.1 (4)`) -/
section Grid2dGraph

/-- The 2D grid graph (`S.5.A.1 (4)`): `pathGraph (r + 1) □ pathGraph (c + 1)`. -/
@[expose, nolint defsWithUnderscore]
def grid2dGraph (r c : ℕ) : SimpleGraph (Fin (r + 1) × Fin (c + 1)) :=
  pathGraph (r + 1) □ pathGraph (c + 1)
/-- Canonical-carrier equality with `Combinatorics.Grid.rectGridGraph (r + 1) (c + 1)`. -/
theorem grid2dGraph_eq_rectGridGraph (r c : ℕ) :
    grid2dGraph r c = Combinatorics.Grid.rectGridGraph (r + 1) (c + 1) :=
  (Combinatorics.Grid.rectGridGraph_eq_boxProd (r + 1) (c + 1)).symm
/-- Adjacency characterization for `grid2dGraph`. -/
@[simp, grind =] theorem grid2dGraph_adj {r c : ℕ} {x y : Fin (r + 1) × Fin (c + 1)} :
    (grid2dGraph r c).Adj x y ↔ ((pathGraph (r + 1)).Adj x.1 y.1 ∧ x.2 = y.2) ∨
      ((pathGraph (c + 1)).Adj x.2 y.2 ∧ x.1 = y.1) := Iff.rfl
/-- Decidable adjacency instance for `grid2dGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelGrid2dGraphAdj (r c : ℕ) : DecidableRel (grid2dGraph r c).Adj :=
  fun _ _ ↦ decidable_of_iff' _ grid2dGraph_adj
/-- The system size of `grid2dGraph r c` is $N = (r + 1)(c + 1)$. -/
theorem systemSize_lapMatrix_grid2dGraph (r c : ℕ) :
    systemSize ((grid2dGraph r c).lapMatrix ℝ) = (r + 1) * (c + 1) := by
  simp
/-- Every 2D grid graph `grid2dGraph r c` is connected. -/
theorem grid2dGraph_connected (r c : ℕ) : (grid2dGraph r c).Connected :=
  (connected_pathGraph.mpr (Nat.succ_ne_zero r)).boxProd
    (connected_pathGraph.mpr (Nat.succ_ne_zero c))
/-- Every vertex of `grid2dGraph r c` has degree at most `4`. -/
theorem degree_grid2dGraph_le (r c : ℕ) (v : Fin (r + 1) × Fin (c + 1)) :
    (grid2dGraph r c).degree v ≤ 4 := by
  rw [deg_box_eq (pathGraph (r + 1)) (pathGraph (c + 1)) (grid2dGraph r c) rfl]
  exact Nat.add_le_add (deg_path_le (r + 1) v.1) (deg_path_le (c + 1) v.2)
/-- Every 2D grid graph Laplacian has sparsity at most `5`. -/
theorem matrixSparsity_lapMatrix_grid2dGraph_le (r c : ℕ) :
    matrixSparsity ((grid2dGraph r c).lapMatrix ℝ) ≤ 5 :=
  sparsity_le_of_deg _ (degree_grid2dGraph_le r c)
/-- When `2 ≤ r` and `2 ≤ c`, `grid2dGraph r c` has exact Laplacian sparsity `5`. -/
theorem matrixSparsity_lapMatrix_grid2dGraph {r c : ℕ} (hr : 2 ≤ r) (hc : 2 ≤ c) :
    matrixSparsity ((grid2dGraph r c).lapMatrix ℝ) = 5 :=
  sparsity_eq_of_deg _ (degree_grid2dGraph_le r c) (⟨1, by omega⟩, ⟨1, by omega⟩) (by
    rw [deg_box_eq (pathGraph (r + 1)) (pathGraph (c + 1)) (grid2dGraph r c) rfl,
      deg_path_one (by omega : 3 ≤ r + 1), deg_path_one (by omega : 3 ≤ c + 1)]) (by omega)
/-- Isomorphism between `grid2dGraph (n - 1) (n - 1)` and `boxPower 2 (pathGraph n)` (`1 ≤ n`). -/
@[expose, nolint defsWithUnderscore]
def grid2dGraphSquareIsoBoxPower (n : ℕ) (hn : 1 ≤ n) :
    grid2dGraph (n - 1) (n - 1) ≃g boxPower 2 (pathGraph n) where
  toFun p := ![⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩]
  invFun f := (⟨(f 0).1, by omega⟩, ⟨(f 1).1, by omega⟩)
  left_inv _ := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl
  map_rel_iff' := by simp [boxPower_adj, grid2dGraph_adj, Fin.exists_fin_two, Fin.forall_fin_two,
    pathGraph_adj, Fin.ext_iff, Fin.isValue]
/-- Exact algebraic connectivity of the $n \times n$ square grid (`2 ≤ n`). -/
theorem algebraicConnectivity_grid2dGraph_square {n : ℕ} (hn : 2 ≤ n) :
    (grid2dGraph (n - 1) (n - 1)).algebraicConnectivity =
      4 * (Real.sin (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
  rw [(grid2dGraphSquareIsoBoxPower n (by omega)).algebraicConnectivity_eq,
    algebraicConnectivity_boxPower_pathGraph (by decide) hn]

/-- Rectangular 2D grid condition-number lower bound (`1 ≤ c`): $\Omega((c+1)^2)$. -/
theorem finiteConditionNumber_lapMatrix_grid2dGraph_ge (r : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    2 * ((c + 1 : ℝ) ^ 2) / Real.pi ^ 2 ≤
      finiteConditionNumber ((grid2dGraph r c).lapMatrix ℝ) := by
  have hac : (grid2dGraph r c).algebraicConnectivity ≤ Real.pi ^ 2 / (c + 1 : ℝ) ^ 2 := by
    have := nt_fin (by omega : 2 ≤ c + 1)
    refine (algebraicConnectivity_boxProd_le_right _ _).trans ?_
    rw [algebraicConnectivity_pathGraph (by omega)]
    simpa [Nat.cast_add, Nat.cast_one] using sin_div_le (c + 1) (by omega)
  simpa [div_div_eq_mul_div] using kappa_ge_of_adj (grid2dGraph_connected r c)
    (by simp [grid2dGraph_adj, pathGraph_adj] : (grid2dGraph r c).Adj (0, 0) (0, ⟨1, by omega⟩))
    hac

/-- Square $n \times n$ grid condition-number lower bound (`2 ≤ n`): $\Omega(N)$ in $N = n^2$. -/
theorem finiteConditionNumber_lapMatrix_grid2dGraph_square_ge {n : ℕ} (hn : 2 ≤ n) :
    2 * (n : ℝ) ^ 2 / Real.pi ^ 2 ≤
      finiteConditionNumber ((grid2dGraph (n - 1) (n - 1)).lapMatrix ℝ) := by
  have h := finiteConditionNumber_lapMatrix_grid2dGraph_ge (n - 1) (c := n - 1) (by omega)
  rwa [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]] at h
end Grid2dGraph

/-! ### 5. Hexagonal (`S.5.A.1 (5)`) and Triangular (`S.5.A.1 (6)`) Lattices -/
section HexAndTriLattices

/-- Second dropped corner `(2r + 1, c)` (even `c`) or `(0, c)` (odd `c`). -/
@[expose, nolint defsWithUnderscore] def hexCornerDrop (r c : ℕ) : Fin (2 * r + 2) × Fin (c + 1) :=
  (⟨if Even c then 2 * r + 1 else 0, by split_ifs <;> omega⟩, ⟨c, Nat.lt_succ_self c⟩)
/-- Vertex set of the hexagonal lattice with `r` rows and `c` columns of hexagons. -/
@[nolint defsWithUnderscore] abbrev HexLatticeVertex (r c : ℕ) :=
  {p : Fin (2 * r + 2) × Fin (c + 1) // p ≠ (0, 0) ∧ p ≠ hexCornerDrop r c}
/-- For `1 ≤ c`, `HexLatticeVertex r c` has `2 * (r + 1) * (c + 1) - 2` vertices. -/
theorem card_hexLatticeVertex (r : ℕ) {c : ℕ} (hc : 1 ≤ c) :
    Fintype.card (HexLatticeVertex r c) = 2 * (r + 1) * (c + 1) - 2 := by
  have hne : ((0, 0) : Fin (2 * r + 2) × Fin (c + 1)) ≠ hexCornerDrop r c := fun h ↦ by
    have := congrArg (fun x ↦ x.2.val) h; simp [hexCornerDrop] at this; omega
  rw [Fintype.card_subtype, show (Finset.univ.filter fun p : Fin (2 * r + 2) × Fin (c + 1) ↦
      p ≠ (0, 0) ∧ p ≠ hexCornerDrop r c) = Finset.univ \ {(0, 0), hexCornerDrop r c} by
    ext p; simp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hne,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring_nf

/-- The hexagonal lattice graph with `r` rows and `c` columns of hexagons (`S.5.A.1 (5)`). -/
@[expose, nolint defsWithUnderscore]
def hexagonalLatticeGraph (r c : ℕ) : SimpleGraph (HexLatticeVertex r c) where
  Adj p q := ((p.1.1.val + 1 = q.1.1.val ∨ q.1.1.val + 1 = p.1.1.val) ∧ p.1.2 = q.1.2) ∨
    (p.1.1 = q.1.1 ∧ ((p.1.2.val + 1 = q.1.2.val ∧ (p.1.1.val + p.1.2.val) % 2 = 1) ∨
      (q.1.2.val + 1 = p.1.2.val ∧ (q.1.1.val + q.1.2.val) % 2 = 1)))
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> simp_all⟩
  loopless := ⟨fun p h ↦ by rcases h with ⟨h1 | h1, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨h2, _⟩⟩ <;> omega⟩
/-- Adjacency characterization for `hexagonalLatticeGraph`. -/
@[simp, grind =] theorem hexagonalLatticeGraph_adj {r c : ℕ} {p q : HexLatticeVertex r c} :
    (hexagonalLatticeGraph r c).Adj p q ↔
      ((p.1.1.val + 1 = q.1.1.val ∨ q.1.1.val + 1 = p.1.1.val) ∧ p.1.2 = q.1.2) ∨
        (p.1.1 = q.1.1 ∧ ((p.1.2.val + 1 = q.1.2.val ∧ (p.1.1.val + p.1.2.val) % 2 = 1) ∨
          (q.1.2.val + 1 = p.1.2.val ∧ (q.1.1.val + q.1.2.val) % 2 = 1))) := Iff.rfl
/-- Decidable adjacency instance for `hexagonalLatticeGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelHexagonalLatticeGraphAdj (r c : ℕ) :
    DecidableRel (hexagonalLatticeGraph r c).Adj :=
  fun _ _ ↦ decidable_of_iff' _ hexagonalLatticeGraph_adj

/-- Every vertex of `hexagonalLatticeGraph r c` has degree at most `3`. -/
theorem degree_hexagonalLatticeGraph_le (r c : ℕ) (p : HexLatticeVertex r c) :
    (hexagonalLatticeGraph r c).degree p ≤ 3 :=
  deg_le_of_list _ p (fun q ↦ (q.1.1.val, q.1.2.val))
    (fun _ _ h ↦ Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h))))
    [(p.1.1.val + 1, p.1.2.val), (p.1.1.val - 1, p.1.2.val),
      (p.1.1.val, if (p.1.1.val + p.1.2.val) % 2 = 1 then p.1.2.val + 1 else p.1.2.val - 1)]
    fun q hq ↦ by
      simp only [hexagonalLatticeGraph_adj, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at hq ⊢
      rcases hq with ⟨h1 | h1, h2⟩ | ⟨h1, ⟨h2, hp⟩ | ⟨h2, hp⟩⟩
      · exact Or.inl ⟨h1.symm, (congrArg Fin.val h2).symm⟩
      · exact Or.inr (Or.inl ⟨by omega, (congrArg Fin.val h2).symm⟩)
      · exact Or.inr (Or.inr ⟨(congrArg Fin.val h1).symm, by split_ifs; omega⟩)
      · exact Or.inr (Or.inr ⟨(congrArg Fin.val h1).symm, by split_ifs <;> omega⟩)
/-- The Laplacian matrix of `hexagonalLatticeGraph r c` has sparsity at most `4`. -/
theorem matrixSparsity_lapMatrix_hexagonalLatticeGraph_le (r c : ℕ) :
    matrixSparsity ((hexagonalLatticeGraph r c).lapMatrix ℝ) ≤ 4 :=
  sparsity_le_of_deg _ (degree_hexagonalLatticeGraph_le r c)

/-- Every hexagonal lattice graph with `1 ≤ r` and `1 ≤ c` is connected. -/
theorem hexagonalLatticeGraph_connected {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    (hexagonalLatticeGraph r c).Connected := by
  let G := hexagonalLatticeGraph r c
  have hok (k : ℕ) (hk : 1 ≤ k ∧ k < 2 * r + 1) (j : Fin (c + 1)) :
      ((⟨k, by omega⟩, j) : Fin (2 * r + 2) × Fin (c + 1)) ≠ (0, 0) ∧
        ((⟨k, by omega⟩, j) : Fin (2 * r + 2) × Fin (c + 1)) ≠ hexCornerDrop r c :=
    ⟨fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; simp at this; omega, fun h ↦ by
      have h1 := congrArg (fun x ↦ x.1.val) h
      simp [hexCornerDrop] at h1; split_ifs at h1 <;> omega⟩
  let base (j) : HexLatticeVertex r c := ⟨(⟨1, by omega⟩, j), hok 1 (by omega) j⟩
  let mid (j) : HexLatticeVertex r c := ⟨(⟨2, by omega⟩, j), hok 2 (by omega) j⟩
  have hcol : ∀ p : HexLatticeVertex r c, G.Reachable p (base p.1.2) := by
    rintro ⟨⟨⟨i, hi⟩, j⟩, hp⟩; induction i with
    | zero => exact Adj.reachable (Or.inl ⟨Or.inl rfl, rfl⟩)
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0; · exact Reachable.refl _
      have hkm := hok k ⟨by omega, by omega⟩ j
      exact (Adj.reachable (v := ⟨(⟨k, by omega⟩, j), hkm⟩)
        (Or.inl ⟨Or.inr rfl, rfl⟩)).trans (ih _ hkm)
  have hrow : ∀ k (hk : k < c + 1), G.Reachable (base ⟨0, by omega⟩) (base ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => exact fun _ ↦ Reachable.refl _
    | succ k ih =>
      intro hk; refine (ih (by omega)).trans ?_; by_cases hev : k % 2 = 0
      · exact Adj.reachable (Or.inr ⟨rfl, Or.inl ⟨rfl, by simp [base]; omega⟩⟩)
      · exact (Adj.reachable (v := mid ⟨k, by omega⟩) (Or.inl ⟨Or.inl rfl, rfl⟩)).trans
          ((Adj.reachable (v := mid ⟨k + 1, hk⟩) (Or.inr ⟨rfl, Or.inl
            ⟨rfl, by simp [mid]; omega⟩⟩)).trans (Adj.reachable (Or.inl ⟨Or.inr rfl, rfl⟩)))
  exact { nonempty := ⟨base 0⟩, preconnected := fun p q ↦ ((hcol p).trans
    (hrow p.1.2.val p.1.2.isLt).symm).trans ((hrow q.1.2.val q.1.2.isLt).trans (hcol q).symm) }

/-- Triangular lattice vertex set (`S.5.A.1 (6)`): row `i` has `(c + 3 - i % 2) / 2` vertices. -/
@[nolint defsWithUnderscore] abbrev TriLatticeVertex (r c : ℕ) :=
  {p : Fin (r + 1) × Fin ((c + 3) / 2 + 1) // p.2.val < (c + 3 - p.1.val % 2) / 2}

private lemma sum_triRowCount (c m : ℕ) :
    ∑ i ∈ Finset.range m, (c + 3 - i % 2) / 2 = (m * (c + 2) + 1) / 2 := by
  induction m using Nat.twoStepInduction with
  | zero | one => simp
  | more m ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hpair : (c + 3 - m % 2) / 2 + (c + 3 - (m + 1) % 2) / 2 = c + 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod] <;> omega
    rw [show (m + 2) * (c + 2) + 1 = (m * (c + 2) + 1) + 2 * (c + 2) by ring,
      Nat.add_mul_div_left _ _ two_pos]; omega

/-- The vertex count of `TriLatticeVertex r c` equals `((r + 1) * (c + 2) + 1) / 2`. -/
theorem card_triLatticeVertex (r c : ℕ) :
    Fintype.card (TriLatticeVertex r c) = ((r + 1) * (c + 2) + 1) / 2 := by
  rw [Fintype.card_congr (⟨fun p ↦ ⟨p.1.1, ⟨p.1.2.val, p.2⟩⟩,
    fun s ↦ ⟨(s.1, ⟨s.2.val, by have := s.2.isLt; omega⟩), s.2.isLt⟩,
    fun _ ↦ Subtype.ext (Prod.ext rfl (Fin.ext rfl)),
    fun _ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩ :
      TriLatticeVertex r c ≃ Σ i : Fin (r + 1), Fin ((c + 3 - i.val % 2) / 2)),
    Fintype.card_sigma]
  simp_rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i ↦ (c + 3 - i % 2) / 2) (r + 1)]
  exact sum_triRowCount c (r + 1)

/-- Cross-row triangular lattice adjacency step between row `p₁` and row `q₁ = p₁ + 1`. -/
@[nolint defsWithUnderscore] abbrev triRowStep (p₁ p₂ q₁ q₂ : ℕ) : Prop :=
  p₁ + 1 = q₁ ∧
    ((p₁ % 2 = 0 ∧ (q₂ = p₂ ∨ q₂ + 1 = p₂)) ∨ (p₁ % 2 = 1 ∧ (q₂ = p₂ ∨ q₂ = p₂ + 1)))

/-- The triangular lattice graph with `r` rows and `c` columns (`S.5.A.1 (6)`). -/
@[expose, nolint defsWithUnderscore]
def triangularLatticeGraph (r c : ℕ) : SimpleGraph (TriLatticeVertex r c) where
  Adj p q := (p.1.1 = q.1.1 ∧ (p.1.2.val + 1 = q.1.2.val ∨ q.1.2.val + 1 = p.1.2.val)) ∨
    triRowStep p.1.1.val p.1.2.val q.1.1.val q.1.2.val ∨
    triRowStep q.1.1.val q.1.2.val p.1.1.val p.1.2.val
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2 | h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, Or.inr h2⟩
    · exact Or.inl ⟨h1.symm, Or.inl h2⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun p h ↦ by rcases h with ⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩
/-- Adjacency characterization for `triangularLatticeGraph`. -/
@[simp, grind =] theorem triangularLatticeGraph_adj {r c : ℕ} {p q : TriLatticeVertex r c} :
    (triangularLatticeGraph r c).Adj p q ↔
      (p.1.1 = q.1.1 ∧ (p.1.2.val + 1 = q.1.2.val ∨ q.1.2.val + 1 = p.1.2.val)) ∨
        triRowStep p.1.1.val p.1.2.val q.1.1.val q.1.2.val ∨
        triRowStep q.1.1.val q.1.2.val p.1.1.val p.1.2.val := Iff.rfl
/-- Decidable adjacency instance for `triangularLatticeGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelTriangularLatticeGraphAdj (r c : ℕ) :
    DecidableRel (triangularLatticeGraph r c).Adj :=
  fun _ _ ↦ decidable_of_iff' _ triangularLatticeGraph_adj

/-- Every vertex of `triangularLatticeGraph r c` has degree at most `6`. -/
theorem degree_triangularLatticeGraph_le (r c : ℕ) (p : TriLatticeVertex r c) :
    (triangularLatticeGraph r c).degree p ≤ 6 :=
  deg_le_of_list _ p (fun q ↦ (q.1.1.val, q.1.2.val))
    (fun _ _ h ↦ Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h))))
    [(p.1.1.val, p.1.2.val + 1), (p.1.1.val, p.1.2.val - 1), (p.1.1.val + 1, p.1.2.val),
      (p.1.1.val + 1, if p.1.1.val % 2 = 0 then p.1.2.val - 1 else p.1.2.val + 1),
      (p.1.1.val - 1, p.1.2.val),
      (p.1.1.val - 1, if (p.1.1.val - 1) % 2 = 0 then p.1.2.val + 1 else p.1.2.val - 1)]
    fun q hq ↦ by
      simp only [triangularLatticeGraph_adj, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at hq ⊢
      rcases hq with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(congrArg Fin.val h1).symm, h2.symm⟩
      · exact Or.inr (Or.inl ⟨(congrArg Fin.val h1).symm, by omega⟩)
      · by_cases hq2 : q.1.2.val = p.1.2.val
        · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, hq2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, by
            rcases h2 with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> split_ifs <;> omega⟩)))
      · by_cases hq2 : q.1.2.val = p.1.2.val
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hq2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by
            rcases h2 with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> split_ifs <;> omega⟩))))
/-- The Laplacian matrix of `triangularLatticeGraph r c` has sparsity at most `7`. -/
theorem matrixSparsity_lapMatrix_triangularLatticeGraph_le (r c : ℕ) :
    matrixSparsity ((triangularLatticeGraph r c).lapMatrix ℝ) ≤ 7 :=
  sparsity_le_of_deg _ (degree_triangularLatticeGraph_le r c)

/-- Every triangular lattice graph `triangularLatticeGraph r c` is connected. -/
theorem triangularLatticeGraph_connected (r c : ℕ) : (triangularLatticeGraph r c).Connected := by
  let row0 (i : Fin (r + 1)) : TriLatticeVertex r c :=
    ⟨(i, ⟨0, by omega⟩), Nat.div_pos (by have := Nat.mod_lt i.val two_pos; omega) two_pos⟩
  have hrow : ∀ p : TriLatticeVertex r c,
      (triangularLatticeGraph r c).Reachable p (row0 p.1.1) := by
    rintro ⟨⟨i, ⟨j, hj⟩⟩, hlt⟩; induction j with
    | zero => exact Reachable.refl _
    | succ k ih => exact (Adj.reachable (v := ⟨(i, ⟨k, by omega⟩), Nat.lt_of_succ_lt hlt⟩)
        (Or.inl ⟨rfl, Or.inr rfl⟩)).trans (ih (by omega) _)
  have hcol : ∀ k (hk : k < r + 1),
      (triangularLatticeGraph r c).Reachable (row0 ⟨0, by omega⟩) (row0 ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => exact fun _ ↦ Reachable.refl _
    | succ k ih =>
      intro hk; refine (ih (by omega)).trans (Adj.reachable (Or.inr (Or.inl ⟨rfl, ?_⟩)))
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      exacts [Or.inl ⟨hk0, Or.inl rfl⟩, Or.inr ⟨hk1, Or.inl rfl⟩]
  exact { nonempty := ⟨row0 0⟩, preconnected := fun p q ↦ ((hrow p).trans
    (hcol p.1.1.val p.1.1.isLt).symm).trans ((hcol q.1.1.val q.1.1.isLt).trans (hrow q).symm) }
end HexAndTriLattices

/-! ### 6. Ladder (`S.5.A.1 (11)`) and Circular Ladder (`S.5.A.1 (12)`) Graphs -/
section Ladders

/-- The 1D ladder graph of order $N = 2n$ (`S.5.A.1 (11)`): `pathGraph n □ pathGraph 2`. -/
@[expose, nolint defsWithUnderscore]
def ladderGraph (n : ℕ) : SimpleGraph (Fin n × Fin 2) := pathGraph n □ pathGraph 2
/-- Adjacency characterization for `ladderGraph`. -/
@[simp, grind =] theorem ladderGraph_adj {n : ℕ} {x y : Fin n × Fin 2} :
    (ladderGraph n).Adj x y ↔ ((pathGraph n).Adj x.1 y.1 ∧ x.2 = y.2) ∨
      ((pathGraph 2).Adj x.2 y.2 ∧ x.1 = y.1) := Iff.rfl
/-- Decidable adjacency instance for `ladderGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelLadderGraphAdj (n : ℕ) : DecidableRel (ladderGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ ladderGraph_adj
/-- The system size of `ladderGraph n` is $N = 2n$. -/
theorem systemSize_lapMatrix_ladderGraph (n : ℕ) :
    systemSize ((ladderGraph n).lapMatrix ℝ) = 2 * n := by
  simp [mul_comm]
/-- For `1 ≤ n`, `ladderGraph n` is connected. -/
theorem ladderGraph_connected {n : ℕ} (hn : 1 ≤ n) : (ladderGraph n).Connected :=
  (connected_pathGraph.mpr (by omega)).boxProd (connected_pathGraph.mpr (by decide))
/-- Every vertex of `ladderGraph n` has degree at most `3`. -/
theorem degree_ladderGraph_le (n : ℕ) (v : Fin n × Fin 2) : (ladderGraph n).degree v ≤ 3 := by
  rw [deg_box_eq (pathGraph n) (pathGraph 2) (ladderGraph n) rfl, deg_path_two]
  have := deg_path_le n v.1; omega
/-- Every ladder graph Laplacian has sparsity at most `4`. -/
theorem matrixSparsity_lapMatrix_ladderGraph_le (n : ℕ) :
    matrixSparsity ((ladderGraph n).lapMatrix ℝ) ≤ 4 :=
  sparsity_le_of_deg _ (degree_ladderGraph_le n)
/-- For `3 ≤ n`, `ladderGraph n` has exact Laplacian sparsity `4` (`S.5.A.1 (11)`). -/
theorem matrixSparsity_lapMatrix_ladderGraph {n : ℕ} (hn : 3 ≤ n) :
    matrixSparsity ((ladderGraph n).lapMatrix ℝ) = 4 :=
  sparsity_eq_of_deg _ (degree_ladderGraph_le n) (⟨1, by omega⟩, 0) (by
    rw [deg_box_eq (pathGraph n) (pathGraph 2) (ladderGraph n) rfl,
      deg_path_one hn, deg_path_two]) (by omega)
/-- Upper bound on the algebraic connectivity of `ladderGraph n` (`2 ≤ n`). -/
theorem algebraicConnectivity_ladderGraph_le {n : ℕ} (hn : 2 ≤ n) :
    (ladderGraph n).algebraicConnectivity ≤ Real.pi ^ 2 / (n : ℝ) ^ 2 := by
  have := nt_fin hn
  refine (algebraicConnectivity_boxProd_le_left (pathGraph n) (pathGraph 2)).trans ?_
  rw [algebraicConnectivity_pathGraph hn]; exact sin_div_le n (by omega)
/-- Quadratic condition-number lower bound for `ladderGraph n` (`2 ≤ n`): $\Omega(N^2)$. -/
theorem finiteConditionNumber_lapMatrix_ladderGraph_ge {n : ℕ} (hn : 2 ≤ n) :
    2 * (n : ℝ) ^ 2 / Real.pi ^ 2 ≤ finiteConditionNumber ((ladderGraph n).lapMatrix ℝ) := by
  simpa [div_div_eq_mul_div] using kappa_ge_of_adj (ladderGraph_connected (by omega))
    (by simp [ladderGraph_adj, pathGraph_adj] :
      (ladderGraph n).Adj (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 1))
    (algebraicConnectivity_ladderGraph_le hn)

/-- The circular ladder graph of order $N = 2n$ (`S.5.A.1 (12)`): `cycleGraph n □ pathGraph 2`. -/
@[expose, nolint defsWithUnderscore]
def circularLadderGraph (n : ℕ) : SimpleGraph (Fin n × Fin 2) := cycleGraph n □ pathGraph 2
/-- Adjacency characterization for `circularLadderGraph`. -/
@[simp, grind =] theorem circularLadderGraph_adj {n : ℕ} {x y : Fin n × Fin 2} :
    (circularLadderGraph n).Adj x y ↔ ((cycleGraph n).Adj x.1 y.1 ∧ x.2 = y.2) ∨
      ((pathGraph 2).Adj x.2 y.2 ∧ x.1 = y.1) := Iff.rfl
/-- Decidable adjacency instance for `circularLadderGraph`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelCircularLadderGraphAdj (n : ℕ) :
    DecidableRel (circularLadderGraph n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ circularLadderGraph_adj
/-- For `3 ≤ n`, `circularLadderGraph n` is connected. -/
theorem circularLadderGraph_connected {n : ℕ} (hn : 3 ≤ n) : (circularLadderGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (connected_cycleGraph_add_one : (cycleGraph (m + 1)).Connected).boxProd
    (connected_pathGraph.mpr (by decide))
/-- For `3 ≤ n`, `circularLadderGraph n` is $3$-regular. -/
theorem isRegularOfDegree_circularLadderGraph {n : ℕ} (hn : 3 ≤ n) :
    (circularLadderGraph n).IsRegularOfDegree 3 := by
  intro v; obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [deg_box_eq (cycleGraph (m + 3)) (pathGraph 2) (circularLadderGraph (m + 3)) rfl,
    cycleGraph_degree_three_le, deg_path_two]
/-- For `3 ≤ n`, the Laplacian sparsity of `circularLadderGraph n` equals `4` (`S.5.A.1 (12)`). -/
theorem matrixSparsity_lapMatrix_circularLadderGraph {n : ℕ} (hn : 3 ≤ n) :
    matrixSparsity ((circularLadderGraph n).lapMatrix ℝ) = 4 := by
  have : Nonempty (Fin n × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  refine matrixSparsity_eq_of_const ((circularLadderGraph n).lapMatrix ℝ) fun v ↦ ?_
  rw [rowNonzeros_lapMatrix_simpleGraph, isRegularOfDegree_circularLadderGraph hn v]; norm_num
/-- Upper bound on the algebraic connectivity of `circularLadderGraph n` (`3 ≤ n`). -/
theorem algebraicConnectivity_circularLadderGraph_le {n : ℕ} (hn : 3 ≤ n) :
    (circularLadderGraph n).algebraicConnectivity ≤ 2 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) ∧
      (circularLadderGraph n).algebraicConnectivity ≤ 4 * Real.pi ^ 2 / (n : ℝ) ^ 2 := by
  have := nt_fin (by omega : 2 ≤ n)
  have h1 : (circularLadderGraph n).algebraicConnectivity ≤
      2 - 2 * Real.cos (2 * Real.pi / (n : ℝ)) := by
    rw [← algebraicConnectivity_cycleGraph hn]
    exact algebraicConnectivity_boxProd_le_left (cycleGraph n) (pathGraph 2)
  exact ⟨h1, h1.trans (cos_div_le n (by omega))⟩
/-- Condition-number lower bound for `circularLadderGraph n` (`3 ≤ n`): $\Omega(N^2)$. -/
theorem finiteConditionNumber_lapMatrix_circularLadderGraph_ge {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ 2 / (2 * Real.pi ^ 2) ≤
      finiteConditionNumber ((circularLadderGraph n).lapMatrix ℝ) := by
  have hres := kappa_ge_of_adj (circularLadderGraph_connected hn)
    (by simp [circularLadderGraph_adj, pathGraph_adj] :
      (circularLadderGraph n).Adj (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 1))
    (algebraicConnectivity_circularLadderGraph_le hn).2
  rwa [show 2 / (4 * Real.pi ^ 2 / (n : ℝ) ^ 2) = (n : ℝ) ^ 2 / (2 * Real.pi ^ 2) by
    field_simp; ring] at hres
end Ladders

/-! ### 7. Ring of Cliques (`S.5.A.1 (13)`) -/
section RingOfCliques

/-- The ring of `n` triangle cliques $K_3$ (`N = 3n` vertices, Section S.5.A.1 (13)). -/
@[expose, nolint defsWithUnderscore]
def ringOfCliques (n : ℕ) : SimpleGraph (Fin n × Fin 3) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ ((u.1.val + 1) % n = v.1.val ∧ u.2 = 0 ∧ v.2 = 1) ∨
    ((v.1.val + 1) % n = u.1.val ∧ v.2 = 0 ∧ u.2 = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨h1, h2⟩ | h | h <;> simp_all [ne_comm]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, hne⟩ | ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ <;> simp_all⟩
/-- Adjacency characterization for `ringOfCliques`. -/
@[simp, grind =] theorem ringOfCliques_adj {n : ℕ} {u v : Fin n × Fin 3} :
    (ringOfCliques n).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ ((u.1.val + 1) % n = v.1.val ∧ u.2 = 0 ∧ v.2 = 1) ∨
        ((v.1.val + 1) % n = u.1.val ∧ v.2 = 0 ∧ u.2 = 1) := Iff.rfl
/-- Decidable adjacency instance for `ringOfCliques`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelRingOfCliquesAdj (n : ℕ) : DecidableRel (ringOfCliques n).Adj :=
  fun _ _ ↦ decidable_of_iff' _ ringOfCliques_adj
/-- The system size of `ringOfCliques n` is $N = 3n$. -/
theorem systemSize_lapMatrix_ringOfCliques (n : ℕ) :
    systemSize ((ringOfCliques n).lapMatrix ℝ) = 3 * n := by
  simp [mul_comm]

/-- Every vertex of `ringOfCliques n` has degree at most `3`. -/
theorem degree_ringOfCliques_le (n : ℕ) (u : Fin n × Fin 3) : (ringOfCliques n).degree u ≤ 3 :=
  have : NeZero n := ⟨Nat.ne_of_gt u.1.pos⟩
  deg_le_of_list _ u id Function.injective_id
    [(u.1, u.2 + 1), (u.1, u.2 + 2), if u.2 = 0 then (u.1 + 1, 1) else (u.1 - 1, 0)]
    fun ⟨v1, v2⟩ hv ↦ by
      have hmod (a b : Fin n) : (a.val + 1) % n = b.val ↔ a + 1 = b := by
        rw [Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      rcases u with ⟨u1, u2⟩; simp only [ringOfCliques_adj, hmod, List.mem_cons,
        List.not_mem_nil, or_false] at hv ⊢
      rcases hv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · subst h1; fin_cases u2 <;> fin_cases v2 <;> simp_all
      · exact Or.inr (Or.inr (by simp [h1, h2, h3]))
      · subst h1; exact Or.inr (Or.inr (by simp [h2, h3]))

/-- For `3 ≤ n`, the Laplacian sparsity of `ringOfCliques n` equals `4` (`S.5.A.1 (13)`). -/
theorem matrixSparsity_lapMatrix_ringOfCliques {n : ℕ} (hn : 3 ≤ n) :
    matrixSparsity ((ringOfCliques n).lapMatrix ℝ) = 4 := by
  refine le_antisymm (sparsity_le_of_deg _ (degree_ringOfCliques_le n)) ?_
  let f : Fin 3 → Fin n × Fin 3 := ![(⟨0, by omega⟩, 1), (⟨0, by omega⟩, 2), (⟨1, by omega⟩, 1)]
  have hdeg : 3 ≤ (ringOfCliques n).degree (⟨0, by omega⟩, 0) := by
    rw [← card_neighborFinset_eq_degree]
    refine (Fintype.card_fin 3).symm.trans_le (Finset.card_le_card_of_injOn f
      (fun k _ ↦ by fin_cases k <;> simp [f, ringOfCliques_adj, Fin.ext_iff,
        Nat.mod_eq_of_lt (by omega : 1 < n)])
      (fun a _ b _ h ↦ by fin_cases a <;> fin_cases b <;>
        simp [f, Prod.ext_iff, Fin.ext_iff] at h ⊢))
  refine le_matrixSparsity_of_exists ((ringOfCliques n).lapMatrix ℝ) ⟨(⟨0, by omega⟩, 0), ?_⟩
  rw [rowNonzeros_lapMatrix_simpleGraph, ite_eq_right_iff.mpr fun h ↦ by omega]; omega

/-- For `1 ≤ n`, `ringOfCliques n` is connected. -/
theorem ringOfCliques_connected {n : ℕ} (hn : 1 ≤ n) : (ringOfCliques n).Connected := by
  have hintra (i : Fin n) (a b : Fin 3) : (ringOfCliques n).Reachable (i, a) (i, b) :=
    if hab : a = b then hab ▸ Reachable.refl _ else Adj.reachable (Or.inl ⟨rfl, hab⟩)
  have hstep : ∀ k (hk : k < n), (ringOfCliques n).Reachable (⟨0, by omega⟩, 0) (⟨k, hk⟩, 0) := by
    intro k; induction k with
    | zero => exact fun _ ↦ Reachable.refl _
    | succ k ih => intro hk; exact (ih (by omega)).trans ((Adj.reachable (v := (⟨k + 1, hk⟩, 1))
        (Or.inr (Or.inl ⟨Nat.mod_eq_of_lt hk, rfl, rfl⟩))).trans (hintra ⟨k + 1, hk⟩ 1 0))
  exact { nonempty := ⟨(⟨0, by omega⟩, 0)⟩, preconnected := fun ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ ↦
    ((hintra ⟨i, hi⟩ a 0).trans (hstep i hi).symm).trans ((hstep j hj).trans (hintra ⟨j, hj⟩ 0 b)) }

/-- Algebraic connectivity upper bound for `ringOfCliques n` (`3 ≤ n`): $4\pi^2/(3n^2)$. -/
theorem algebraicConnectivity_ringOfCliques_le {n : ℕ} (hn : 3 ≤ n) :
    (ringOfCliques n).algebraicConnectivity ≤ 4 * Real.pi ^ 2 / (3 * (n : ℝ) ^ 2) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨v, hv1, hv0, hveig⟩ :=
    (cycleGraph (m + 3)).exists_unit_eigenvector_algebraicConnectivity
  let w : Fin (m + 3) × Fin 3 → ℝ := fun p ↦ v p.1
  have hw0 : ∑ p, w p = 0 := by rw [Fintype.sum_prod_type]; simp [w, ← Finset.mul_sum, hv0]
  have hw1 : ∑ p, w p ^ 2 = 3 := by rw [Fintype.sum_prod_type]; simp [w, ← Finset.mul_sum, hv1]
  have hcell (i j : Fin (m + 3)) : (∑ a : Fin 3, ∑ b : Fin 3,
      if (ringOfCliques (m + 3)).Adj (i, a) (j, b) then (v i - v j) ^ 2 else 0) =
      if (cycleGraph (m + 3)).Adj i j then (v i - v j) ^ 2 else 0 := by
    have hsucc (x y : Fin (m + 3)) : (x.val + 1) % (m + 3) = y.val ↔ x + 1 = y := by
      rw [Fin.ext_iff, Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
    by_cases hij : i = j; · subst hij; simp
    simp only [Fin.sum_univ_three, ringOfCliques_adj, hsucc, hij, false_and, false_or,
      cycleGraph_adj, sub_eq_iff_eq_add', eq_comm (a := i), eq_comm (a := j)]
    by_cases h1 : i + 1 = j <;> by_cases h2 : j + 1 = i
    · exfalso; have hv := congrArg Fin.val (add_left_cancel (a := i)
        (by rw [← add_assoc, h1, h2, add_zero]) : (1 : Fin (m + 3)) + 1 = 0)
      rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < m + 3),
        Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3)] at hv; omega
    all_goals simp [h1, h2]
  have hedge : ((1 / 2 : ℝ) * ∑ p, ∑ q,
      if (ringOfCliques (m + 3)).Adj p q then (w p - w q) ^ 2 else 0) =
      (cycleGraph (m + 3)).algebraicConnectivity := by
    simp_rw [Fintype.sum_prod_type]
    have hsw : ∑ i, ∑ a : Fin 3, ∑ j, ∑ b : Fin 3,
        (if (ringOfCliques (m + 3)).Adj (i, a) (j, b) then (v i - v j) ^ 2 else 0) =
        ∑ i, ∑ j, if (cycleGraph (m + 3)).Adj i j then (v i - v j) ^ 2 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_comm]; simp_rw [hcell]
    change (1 / 2 : ℝ) * _ = _; rw [hsw, rayleigh_eq_ac (cycleGraph (m + 3)) hv1 hveig]
  have hray := (ringOfCliques (m + 3)).algebraicConnectivity_mul_sum_sq_le hw0
  rw [hw1, hedge, algebraicConnectivity_cycleGraph (by omega)] at hray
  have hle : (ringOfCliques (m + 3)).algebraicConnectivity * 3 ≤
      4 * Real.pi ^ 2 / ((m + 3 : ℕ) : ℝ) ^ 2 := hray.trans (cos_div_le (m + 3) (by omega))
  linarith [show 4 * Real.pi ^ 2 / (3 * ((m + 3 : ℕ) : ℝ) ^ 2) =
    (4 * Real.pi ^ 2 / ((m + 3 : ℕ) : ℝ) ^ 2) / 3 by ring]

/-- Quadratic condition-number lower bound for `ringOfCliques n` (`3 ≤ n`): $\Omega(N^2)$. -/
theorem finiteConditionNumber_lapMatrix_ringOfCliques_ge {n : ℕ} (hn : 3 ≤ n) :
    3 * (n : ℝ) ^ 2 / (2 * Real.pi ^ 2) ≤
      finiteConditionNumber ((ringOfCliques n).lapMatrix ℝ) := by
  have hres := kappa_ge_of_adj (ringOfCliques_connected (by omega))
    (Or.inl ⟨rfl, by simp⟩ : (ringOfCliques n).Adj (⟨0, by omega⟩, 0) (⟨0, by omega⟩, 1))
    (algebraicConnectivity_ringOfCliques_le hn)
  rwa [show 2 / (4 * Real.pi ^ 2 / (3 * (n : ℝ) ^ 2)) =
    3 * (n : ℝ) ^ 2 / (2 * Real.pi ^ 2) by field_simp; ring] at hres
end RingOfCliques
end Papers.arxiv_2509_00913
end
