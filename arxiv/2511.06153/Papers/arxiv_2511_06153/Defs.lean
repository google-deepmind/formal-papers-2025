module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixtus Dakurah, "Topologically Invariant
   Permutation Test", arXiv:2511.06153 (v2), https://arxiv.org/abs/2511.06153v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import PaperLib.Statistics.Resampling.PermutationTest
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Order.Hom.Basic

/-!
# Core Definitions for Topologically Invariant Permutation Test (`arXiv:2511.06153v2`)

Shared definitions and `@[simp]` / `_def` API lemmas for Section 2 (`Methods`,
`draft.article.tex:103-300`) of Sixtus Dakurah, *Topologically Invariant Permutation Test*
(`arXiv:2511.06153v2`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06153

open AbstractSimplicialComplex
open scoped InnerProductSpace

/-! ### 1. Simplicial Boundary Matrices, Graph Complexes, and Filtration Counts -/

/-- Matrix representation `B_k` of the simplicial boundary operator `∂_{k+1}` with rows indexed
by `k`-simplices `d` and columns indexed by `(k + 1)`-simplices `c` (`draft.article.tex:192-199`,
Eq. `(10)`). -/
def boundaryMatrix {V : Type*} [LinearOrder V] (K : AbstractSimplicialComplex V) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell (k + 1)) ℝ :=
  fun d c ↦ TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d

theorem boundaryMatrix_def {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (k : ℕ) :
    boundaryMatrix K k = fun d c ↦ TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d := by
  delta boundaryMatrix; rfl

@[simp, grind =]
theorem boundaryMatrix_apply {V : Type*} [LinearOrder V]
    (K : AbstractSimplicialComplex V) (k : ℕ)
    (d : K.RealizationCell k) (c : K.RealizationCell (k + 1)) :
    boundaryMatrix K k d c = TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d := by
  delta boundaryMatrix; rfl

/-- The 1-dimensional simplicial complex of a simple graph `G`, obtained as the 1-skeleton of
its clique complex (`draft.article.tex:131`). -/
@[expose] def graphComplex {V : Type*} (G : SimpleGraph V) : AbstractSimplicialComplex V :=
  G.cliqueComplex.skeleton 1

theorem graphComplex_def {V : Type*} (G : SimpleGraph V) :
    graphComplex G = G.cliqueComplex.skeleton 1 := rfl

/-- The 0-th Betti number `β_0(G)` of a graph `G` over `ℝ`. -/
def betti0 {V : Type*} [LinearOrder V] (G : SimpleGraph V) : ℕ :=
  (graphComplex G).bettiNumber ℝ 0

theorem betti0_def {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    betti0 G = (graphComplex G).bettiNumber ℝ 0 := by
  delta betti0; rfl

/-- The 1-st Betti number `β_1(G)` of a graph `G` over `ℝ`. -/
def betti1 {V : Type*} [LinearOrder V] (G : SimpleGraph V) : ℕ :=
  (graphComplex G).bettiNumber ℝ 1

theorem betti1_def {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    betti1 G = (graphComplex G).bettiNumber ℝ 1 := by
  delta betti1; rfl

/-- Threshold graph `X_ε` obtained from edge weight matrix `w : V → V → ℝ` at threshold `ε`,
keeping undirected edges `{u, v}` (`u ≠ v`) with `ε ≤ w u v` and `ε ≤ w v u`
(`draft.article.tex:156-161`, Eq. `(7)`). -/
@[expose] def thresholdGraph {V : Type*} (w : V → V → ℝ) (ε : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ε ≤ w u v ∧ ε ≤ w v u
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem thresholdGraph_def {V : Type*} (w : V → V → ℝ) (ε : ℝ) :
    thresholdGraph w ε =
      { Adj := fun u v ↦ u ≠ v ∧ ε ≤ w u v ∧ ε ≤ w v u
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem thresholdGraph_adj_iff {V : Type*} (w : V → V → ℝ) (ε : ℝ) (u v : V) :
    (thresholdGraph w ε).Adj u v ↔ u ≠ v ∧ ε ≤ w u v ∧ ε ≤ w v u := Iff.rfl

/-- Number of 0D birth values `p - 1` for a complete graph on `p` vertices. -/
@[expose] def birthCount (p : ℕ) : ℕ := p - 1

theorem birthCount_def (p : ℕ) : birthCount p = p - 1 := rfl

/-- Number of 1D death values `(p - 1)(p - 2) / 2` for a complete graph on `p` vertices. -/
@[expose] def deathCount (p : ℕ) : ℕ := (p - 1) * (p - 2) / 2

theorem deathCount_def (p : ℕ) : deathCount p = (p - 1) * (p - 2) / 2 := rfl

/-! ### 2. Spectral Heat Kernel, Truncated Expansion, and Empirical Cell Variance -/

/-- Spectral heat kernel `K_t(c₁, c₂) = ∑_j exp(-λ_j t) u_j(c₁) u_j(c₂)` (`Eq. (13)`). -/
def heatKernel {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (c₁ c₂ : K.RealizationCell k) : ℝ :=
  ∑ j : Fin N, Real.exp (-lam j * t) * u j c₁ * u j c₂

theorem heatKernel_def {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k)) (lam : Fin N → ℝ) (t : ℝ) :
    heatKernel K u lam t = fun c₁ c₂ ↦ ∑ j : Fin N, Real.exp (-lam j * t) * u j c₁ * u j c₂ := by
  delta heatKernel; rfl

@[simp, grind =]
theorem heatKernel_apply {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (c₁ c₂ : K.RealizationCell k) :
    heatKernel K u lam t c₁ c₂ = ∑ j : Fin N, Real.exp (-lam j * t) * u j c₁ * u j c₂ := by
  delta heatKernel; rfl

/-- Spectral heat kernel smoothing `K_t * f = ∑_j exp(-λ_j t) ⟪f, u_j⟫ u_j` (`Eq. (14)`). -/
def heatSmooth {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (f : K.HilbertChain k) : K.HilbertChain k :=
  ∑ j : Fin N, (Real.exp (-lam j * t) * ⟪f, u j⟫_ℝ) • u j

theorem heatSmooth_def {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (f : K.HilbertChain k) :
    heatSmooth K u lam t f = ∑ j : Fin N, (Real.exp (-lam j * t) * ⟪f, u j⟫_ℝ) • u j := by
  delta heatSmooth; rfl

@[simp, grind =]
theorem heatSmooth_apply {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (f : K.HilbertChain k) (c : K.RealizationCell k) :
    (heatSmooth K u lam t f) c = ∑ j : Fin N, Real.exp (-lam j * t) * ⟪f, u j⟫_ℝ * u j c := by
  rw [heatSmooth_def, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [smul_eq_mul]

/-- Truncated spectral heat kernel expansion over `S : Finset (Fin N)` (`Theorem 1`). -/
def heatTrunc {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (S : Finset (Fin N)) (f : K.HilbertChain k) :
    K.HilbertChain k :=
  ∑ j ∈ S, (Real.exp (-lam j * t) * ⟪f, u j⟫_ℝ) • u j

theorem heatTrunc_def {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (S : Finset (Fin N)) (f : K.HilbertChain k) :
    heatTrunc K u lam t S f = ∑ j ∈ S, (Real.exp (-lam j * t) * ⟪f, u j⟫_ℝ) • u j := by
  delta heatTrunc; rfl

@[simp, grind =]
theorem heatTrunc_apply {ι : Type*} (K : AbstractSimplicialComplex ι) {k N : ℕ}
    (u : OrthonormalBasis (Fin N) ℝ (K.HilbertChain k))
    (lam : Fin N → ℝ) (t : ℝ) (S : Finset (Fin N)) (f : K.HilbertChain k)
    (c : K.RealizationCell k) :
    (heatTrunc K u lam t S f) c = ∑ j ∈ S, Real.exp (-lam j * t) * ⟪f, u j⟫_ℝ * u j c := by
  rw [heatTrunc_def, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [smul_eq_mul]

/-- Empirical cross-network mean of a sample `f : Fin M → K.HilbertChain k` at cell `c`. -/
def cellMean {ι : Type*} (K : AbstractSimplicialComplex ι) {k M : ℕ}
    (f : Fin M → K.HilbertChain k) (c : K.RealizationCell k) : ℝ :=
  (1 / (M : ℝ)) * ∑ q : Fin M, f q c

theorem cellMean_def {ι : Type*} (K : AbstractSimplicialComplex ι) {k M : ℕ}
    (f : Fin M → K.HilbertChain k) :
    cellMean K f = fun c ↦ (1 / (M : ℝ)) * ∑ q : Fin M, f q c := by
  delta cellMean; rfl

@[simp, grind =]
theorem cellMean_apply {ι : Type*} (K : AbstractSimplicialComplex ι) {k M : ℕ}
    (f : Fin M → K.HilbertChain k) (c : K.RealizationCell k) :
    cellMean K f c = (1 / (M : ℝ)) * ∑ q : Fin M, f q c := by
  delta cellMean; rfl

/-- Empirical cross-network variance `V_c(f)` of a sample `f : Fin M → K.HilbertChain k` at
cell `c` (`draft.article.tex:247-253`). -/
def cellVariance {ι : Type*} (K : AbstractSimplicialComplex ι) {k M : ℕ}
    (f : Fin M → K.HilbertChain k) (c : K.RealizationCell k) : ℝ :=
  (1 / (M : ℝ)) * ∑ q : Fin M, (f q c - cellMean K f c) ^ 2

theorem cellVariance_def {ι : Type*} (K : AbstractSimplicialComplex ι) {k M : ℕ}
    (f : Fin M → K.HilbertChain k) :
    cellVariance K f = fun c ↦ (1 / (M : ℝ)) * ∑ q : Fin M, (f q c - cellMean K f c) ^ 2 := by
  delta cellVariance; rfl

@[simp, grind =]
theorem cellVariance_apply {ι : Type*} (K : AbstractSimplicialComplex ι) {k M : ℕ}
    (f : Fin M → K.HilbertChain k) (c : K.RealizationCell k) :
    cellVariance K f c = (1 / (M : ℝ)) * ∑ q : Fin M, (f q c - cellMean K f c) ^ 2 := by
  delta cellVariance; rfl

/-! ### 3. Sorted Barcodes, 2-Wasserstein Distance, and Permutation Test Statistic -/

/-- Number of finite 0D birth values `p - 1` of a complete weighted network on `p` nodes. -/
@[expose] def birthBarcodeDim (p : ℕ) : ℕ := p - 1

/-- Number of finite 1D death values `(p - 1)(p - 2) / 2` of a complete network on `p` nodes. -/
@[expose] def deathBarcodeDim (p : ℕ) : ℕ := (p - 1) * (p - 2) / 2

theorem birthBarcodeDim_def : birthBarcodeDim = fun p ↦ p - 1 := rfl
@[simp, grind =] theorem birthBarcodeDim_apply (p : ℕ) : birthBarcodeDim p = p - 1 := rfl
theorem deathBarcodeDim_def : deathBarcodeDim = fun p ↦ (p - 1) * (p - 2) / 2 := rfl
@[simp, grind =] theorem deathBarcodeDim_apply (p : ℕ) :
    deathBarcodeDim p = (p - 1) * (p - 2) / 2 := rfl

/-- Canonical sorted finite persistence barcode of length `m` (`OrderHom (Fin m) ℝ`). -/
abbrev SortedBarcode (m : ℕ) : Type := Fin m →o ℝ

/-- A network's persistence summary consisting of a sorted 0D birth barcode and 1D death barcode. -/
abbrev NetworkBarcode (q₀ q₁ : ℕ) : Type := SortedBarcode q₀ × SortedBarcode q₁

/-- Closed-form squared 2-Wasserstein distance `D_W^2(b₁, b₂) = ∑ k, (b₁ k - b₂ k)^2`. -/
def wassersteinSq {m : ℕ} (b₁ b₂ : SortedBarcode m) : ℝ :=
  ∑ k : Fin m, (b₁ k - b₂ k) ^ 2

theorem wassersteinSq_def {m : ℕ} :
    (wassersteinSq : SortedBarcode m → SortedBarcode m → ℝ) =
      fun b₁ b₂ ↦ ∑ k : Fin m, (b₁ k - b₂ k) ^ 2 := by
  delta wassersteinSq; rfl

@[simp, grind =]
theorem wassersteinSq_apply {m : ℕ} (b₁ b₂ : SortedBarcode m) :
    wassersteinSq b₁ b₂ = ∑ k : Fin m, (b₁ k - b₂ k) ^ 2 := by
  delta wassersteinSq; rfl

/-- Closed-form 2-Wasserstein distance `D_W(b₁, b₂) = √(D_W^2(b₁, b₂))` between sorted barcodes. -/
def wassersteinDist {m : ℕ} (b₁ b₂ : SortedBarcode m) : ℝ :=
  Real.sqrt (wassersteinSq b₁ b₂)

theorem wassersteinDist_def {m : ℕ} :
    (wassersteinDist : SortedBarcode m → SortedBarcode m → ℝ) =
      fun b₁ b₂ ↦ Real.sqrt (wassersteinSq b₁ b₂) := by
  delta wassersteinDist; rfl

@[simp, grind =]
theorem wassersteinDist_apply {m : ℕ} (b₁ b₂ : SortedBarcode m) :
    wassersteinDist b₁ b₂ = Real.sqrt (wassersteinSq b₁ b₂) := by
  delta wassersteinDist; rfl

/-- Pairwise topological loss `L(x, y) = D_{W_0}^2(x.1, y.1) + D_{W_1}^2(x.2, y.2)`. -/
def topologicalLoss {q₀ q₁ : ℕ} (x y : NetworkBarcode q₀ q₁) : ℝ :=
  wassersteinSq x.1 y.1 + wassersteinSq x.2 y.2

theorem topologicalLoss_def {q₀ q₁ : ℕ} :
    (topologicalLoss : NetworkBarcode q₀ q₁ → NetworkBarcode q₀ q₁ → ℝ) =
      fun x y ↦ wassersteinSq x.1 y.1 + wassersteinSq x.2 y.2 := by
  delta topologicalLoss; rfl

@[simp, grind =]
theorem topologicalLoss_apply {q₀ q₁ : ℕ} (x y : NetworkBarcode q₀ q₁) :
    topologicalLoss x y = wassersteinSq x.1 y.1 + wassersteinSq x.2 y.2 := by
  delta topologicalLoss; rfl

/-- Within-group topological loss `L_W(N₁, N₂)` normalized by `C(n₁, 2) + C(n₂, 2)` (`Eq. (18)`). -/
def withinGroupLoss {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) : ℝ :=
  ((∑ i : Fin n₁, ∑ j ∈ Finset.Ioi i, topologicalLoss (N₁ i) (N₁ j)) +
    (∑ i : Fin n₂, ∑ j ∈ Finset.Ioi i, topologicalLoss (N₂ i) (N₂ j))) /
    ((Nat.choose n₁ 2 + Nat.choose n₂ 2 : ℕ) : ℝ)

theorem withinGroupLoss_def {n₁ n₂ q₀ q₁ : ℕ} :
    (withinGroupLoss :
        (Fin n₁ → NetworkBarcode q₀ q₁) → (Fin n₂ → NetworkBarcode q₀ q₁) → ℝ) =
      fun N₁ N₂ ↦
        ((∑ i : Fin n₁, ∑ j ∈ Finset.Ioi i, topologicalLoss (N₁ i) (N₁ j)) +
          (∑ i : Fin n₂, ∑ j ∈ Finset.Ioi i, topologicalLoss (N₂ i) (N₂ j))) /
          ((Nat.choose n₁ 2 + Nat.choose n₂ 2 : ℕ) : ℝ) := by
  delta withinGroupLoss; rfl

@[simp, grind =]
theorem withinGroupLoss_apply {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    withinGroupLoss N₁ N₂ =
      ((∑ i : Fin n₁, ∑ j ∈ Finset.Ioi i, topologicalLoss (N₁ i) (N₁ j)) +
        (∑ i : Fin n₂, ∑ j ∈ Finset.Ioi i, topologicalLoss (N₂ i) (N₂ j))) /
        ((Nat.choose n₁ 2 + Nat.choose n₂ 2 : ℕ) : ℝ) := by
  delta withinGroupLoss; rfl

/-- Between-group topological loss `L_B(N₁, N₂)` normalized by `n₁ * n₂` (`Eq. (19)`). -/
def betweenGroupLoss {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) : ℝ :=
  (∑ i : Fin n₁, ∑ j : Fin n₂, topologicalLoss (N₁ i) (N₂ j)) / ((n₁ * n₂ : ℕ) : ℝ)

theorem betweenGroupLoss_def {n₁ n₂ q₀ q₁ : ℕ} :
    (betweenGroupLoss :
        (Fin n₁ → NetworkBarcode q₀ q₁) → (Fin n₂ → NetworkBarcode q₀ q₁) → ℝ) =
      fun N₁ N₂ ↦
        (∑ i : Fin n₁, ∑ j : Fin n₂, topologicalLoss (N₁ i) (N₂ j)) / ((n₁ * n₂ : ℕ) : ℝ) := by
  delta betweenGroupLoss; rfl

@[simp, grind =]
theorem betweenGroupLoss_apply {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    betweenGroupLoss N₁ N₂ =
      (∑ i : Fin n₁, ∑ j : Fin n₂, topologicalLoss (N₁ i) (N₂ j)) / ((n₁ * n₂ : ℕ) : ℝ) := by
  delta betweenGroupLoss; rfl

/-- Topological permutation test statistic `T(N₁, N₂) = L_B(N₁, N₂) / L_W(N₁, N₂)` (`Eq. (20)`). -/
def testStatistic {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) : ℝ :=
  betweenGroupLoss N₁ N₂ / withinGroupLoss N₁ N₂

theorem testStatistic_def {n₁ n₂ q₀ q₁ : ℕ} :
    (testStatistic :
        (Fin n₁ → NetworkBarcode q₀ q₁) → (Fin n₂ → NetworkBarcode q₀ q₁) → ℝ) =
      fun N₁ N₂ ↦ betweenGroupLoss N₁ N₂ / withinGroupLoss N₁ N₂ := by
  delta testStatistic; rfl

@[simp, grind =]
theorem testStatistic_apply {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    testStatistic N₁ N₂ = betweenGroupLoss N₁ N₂ / withinGroupLoss N₁ N₂ := by
  delta testStatistic; rfl

/-- Topologically invariant resampling of pooled 0D birth barcodes `ξ` and 1D death barcodes `ζ`
under independent permutations `(τB, τD) : Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ +
  n₂))`. -/
def invariantResample {n₁ n₂ q₀ q₁ : ℕ}
    (τB τD : Equiv.Perm (Fin (n₁ + n₂)))
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁) :
    Fin (n₁ + n₂) → NetworkBarcode q₀ q₁ :=
  fun k ↦ (ξ (τB k), ζ (τD k))

theorem invariantResample_def {n₁ n₂ q₀ q₁ : ℕ} :
    (invariantResample :
        Equiv.Perm (Fin (n₁ + n₂)) → Equiv.Perm (Fin (n₁ + n₂)) →
        (Fin (n₁ + n₂) → SortedBarcode q₀) → (Fin (n₁ + n₂) → SortedBarcode q₁) →
        Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) =
      fun τB τD ξ ζ k ↦ (ξ (τB k), ζ (τD k)) := by
  delta invariantResample; rfl

@[simp, grind =]
theorem invariantResample_apply {n₁ n₂ q₀ q₁ : ℕ}
    (τB τD : Equiv.Perm (Fin (n₁ + n₂)))
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁)
    (k : Fin (n₁ + n₂)) :
    invariantResample τB τD ξ ζ k = (ξ (τB k), ζ (τD k)) := by
  delta invariantResample; rfl

/-- Extract the first group `Fin n₁` from a pooled sample on `Fin (n₁ + n₂)`. -/
def groupOneSlice {n₁ n₂ q₀ q₁ : ℕ}
    (N : Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) : Fin n₁ → NetworkBarcode q₀ q₁ :=
  fun i ↦ N (Fin.castAdd n₂ i)

/-- Extract the second group `Fin n₂` from a pooled sample on `Fin (n₁ + n₂)`. -/
def groupTwoSlice {n₁ n₂ q₀ q₁ : ℕ}
    (N : Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) : Fin n₂ → NetworkBarcode q₀ q₁ :=
  fun j ↦ N (Fin.natAdd n₁ j)

theorem groupOneSlice_def {n₁ n₂ q₀ q₁ : ℕ} :
    (groupOneSlice :
        (Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) → Fin n₁ → NetworkBarcode q₀ q₁) =
      fun N i ↦ N (Fin.castAdd n₂ i) := by
  delta groupOneSlice; rfl

@[simp, grind =]
theorem groupOneSlice_apply {n₁ n₂ q₀ q₁ : ℕ}
    (N : Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) (i : Fin n₁) :
    groupOneSlice N i = N (Fin.castAdd n₂ i) := by
  delta groupOneSlice; rfl

theorem groupTwoSlice_def {n₁ n₂ q₀ q₁ : ℕ} :
    (groupTwoSlice :
        (Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) → Fin n₂ → NetworkBarcode q₀ q₁) =
      fun N j ↦ N (Fin.natAdd n₁ j) := by
  delta groupTwoSlice; rfl

@[simp, grind =]
theorem groupTwoSlice_apply {n₁ n₂ q₀ q₁ : ℕ}
    (N : Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) (j : Fin n₂) :
    groupTwoSlice N j = N (Fin.natAdd n₁ j) := by
  delta groupTwoSlice; rfl

/-- Test statistic evaluated on a pooled sample `N : Fin (n₁ + n₂) → NetworkBarcode q₀ q₁`. -/
def resampledTestStatistic (n₁ n₂ : ℕ) {q₀ q₁ : ℕ}
    (N : Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) : ℝ :=
  testStatistic (groupOneSlice N) (groupTwoSlice N)

theorem resampledTestStatistic_def (n₁ n₂ : ℕ) {q₀ q₁ : ℕ} :
    (resampledTestStatistic n₁ n₂ : (Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) → ℝ) =
      fun N ↦ testStatistic (groupOneSlice N) (groupTwoSlice N) := by
  delta resampledTestStatistic; rfl

@[simp, grind =]
theorem resampledTestStatistic_apply (n₁ n₂ : ℕ) {q₀ q₁ : ℕ}
    (N : Fin (n₁ + n₂) → NetworkBarcode q₀ q₁) :
    resampledTestStatistic n₁ n₂ N = testStatistic (groupOneSlice N) (groupTwoSlice N) := by
  delta resampledTestStatistic; rfl

/-- Exact topological permutation test `p`-value (`draft.article.tex:267-298`). -/
def permPValue (n₁ n₂ : ℕ) {q₀ q₁ : ℕ}
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁) : ℝ :=
  (((@Finset.filter (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂)))
      (fun τ ↦
        resampledTestStatistic n₁ n₂ (invariantResample 1 1 ξ ζ) ≤
          resampledTestStatistic n₁ n₂ (invariantResample τ.1 τ.2 ξ ζ))
      (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) /
    ((Fintype.card (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) : ℕ) : ℝ)

theorem permPValue_def (n₁ n₂ : ℕ) {q₀ q₁ : ℕ} :
    (permPValue n₁ n₂ :
        (Fin (n₁ + n₂) → SortedBarcode q₀) → (Fin (n₁ + n₂) → SortedBarcode q₁) → ℝ) =
      fun ξ ζ ↦
        (((@Finset.filter (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂)))
            (fun τ ↦
              resampledTestStatistic n₁ n₂ (invariantResample 1 1 ξ ζ) ≤
                resampledTestStatistic n₁ n₂ (invariantResample τ.1 τ.2 ξ ζ))
            (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) /
          ((Fintype.card (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) : ℕ) : ℝ) := by
  delta permPValue; rfl

@[simp, grind =]
theorem permPValue_apply (n₁ n₂ : ℕ) {q₀ q₁ : ℕ}
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁) :
    permPValue n₁ n₂ ξ ζ =
      (((@Finset.filter (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂)))
          (fun τ ↦
            resampledTestStatistic n₁ n₂ (invariantResample 1 1 ξ ζ) ≤
              resampledTestStatistic n₁ n₂ (invariantResample τ.1 τ.2 ξ ζ))
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) /
        ((Fintype.card (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) : ℕ) : ℝ) := by
  delta permPValue; rfl

/-- Embed independent within-group permutations `(σ₁, σ₂) ∈ S_{n₁} × S_{n₂}` into a block-diagonal
permutation on `Fin (n₁ + n₂)`. -/
@[expose] def withinGroupPerm {n₁ n₂ : ℕ}
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) : Equiv.Perm (Fin (n₁ + n₂)) :=
  finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr σ₁ σ₂).trans finSumFinEquiv)

theorem withinGroupPerm_def {n₁ n₂ : ℕ} :
    (withinGroupPerm :
        Equiv.Perm (Fin n₁) → Equiv.Perm (Fin n₂) → Equiv.Perm (Fin (n₁ + n₂))) =
      fun σ₁ σ₂ ↦
        finSumFinEquiv.symm.trans ((Equiv.Perm.sumCongr σ₁ σ₂).trans finSumFinEquiv) := rfl

end Papers.arxiv_2511_06153
