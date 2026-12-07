module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Zheng Dong, Yao Xie, "Deep
   spatio-temporal point processes: Advances and new directions", arXiv:2504.06364 (v2),
   https://arxiv.org/abs/2504.06364v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Graph-Based STPP Kernels and Spectral / Polynomial Graph Filters

Formalizes Section 3.6 and the directed dynamic-graph influence kernel
mechanism illustrated in Section 5.3 of Cheng, Dong, and Xie, *Deep
Spatio-temporal Point Processes: Advances and New Directions* (`arXiv:2504.06364v2`):

1. **Graph conditional intensity and decomposed kernels**:
   - `graphConditionalIntensity`: $\lambda(t, v) = \mu + \sum_{t_j < t} k(t, t_j, v, v_j)$
     (Eq. (6)).
   - `decoupledGraphKernel`: $k(t, t', v, v') = a_{v,v'} f(t - t')$.
   - `temporalGraphKernel`:
     $k(t, t', v, v') = \sum_{r=1}^R \sum_{l=1}^L \alpha_{rl} \psi_l(t') \varphi_l(t - t')
     B_r(v', v)$ (Eq. (7)).
2. **Graph convolution, Laplacians, and polynomial/spectral graph filters**:
   - `graphConv` ($x \ast B = B x$), Laplacian identity $L = D - A$, positive semidefiniteness,
     quadratic form $x^\top L x = \frac{1}{2} \sum_{i \sim j} (x_i - x_j)^2 \ge 0$, and total-sum
     conservation $\sum_v (L x)_v = 0$.
   - General invertible spectral filter `spectralGraphFilterGL` ($U\,\mathrm{diag}(f)\,U^{-1}$ for
     $U \in \mathrm{GL}(V, \mathbb{R})$) and orthogonal spectral filter `spectralGraphFilter`
     ($U\,\mathrm{diag}(f)\,U^{\top}$ for $U \in \mathrm{O}(V)$).
   - Algebraic polynomial filters `polyGraphFilter` ($\sum_{j=0}^{J-1} h_j S^j$) and 1-indexed
     `polyGraphFilterOne` ($\sum_{j=1}^J h_j S^j$), proving two-way equivalence with spectral
     filters via Lagrange interpolation (`spectralFilterPolyCoeffs`) for both general invertible
     $U \in \mathrm{GL}(V, \mathbb{R})$ and orthogonal real symmetric $S = U \Lambda U^\top$, plus
     positive-semidefiniteness preservation.
3. **Asymmetric directed dynamic-graph witness**:
   - `graphKernel_asymmetric_and_filter_witness` on `SimpleGraph.pathGraph 3` exhibiting simple
     spectrum `{0, 1, 3}`, spectral/Lagrange filter equivalence, PSD filters, and asymmetric
     directed excitation/inhibition (`k 24 23 0 1 < 0 < k 24 23 1 0`).

## Main declarations

- `Papers.arxiv_2504_06364.graphConditionalIntensity`,
  `Papers.arxiv_2504_06364.decoupledGraphKernel`,
  `Papers.arxiv_2504_06364.temporalGraphKernel`,
  `Papers.arxiv_2504_06364.decoupledGraphKernel_eq_temporalGraphKernel`,
  `Papers.arxiv_2504_06364.graphConv`,
  `Papers.arxiv_2504_06364.gnnLayer`,
  `Papers.arxiv_2504_06364.gnnLayer_eq_comp_graphConv`,
  `Papers.arxiv_2504_06364.graphLaplacian_eq_deg_sub_adj`,
  `Papers.arxiv_2504_06364.graphLaplacian_posSemidef`,
  `Papers.arxiv_2504_06364.graphLaplacian_quadForm`,
  `Papers.arxiv_2504_06364.graphLaplacian_quadForm_nonneg`,
  `Papers.arxiv_2504_06364.graphLaplacian_sum_mulVec_eq_zero`,
  `Papers.arxiv_2504_06364.polyGraphFilter`,
  `Papers.arxiv_2504_06364.polyGraphFilterOne`,
  `Papers.arxiv_2504_06364.spectralGraphFilter`,
  `Papers.arxiv_2504_06364.spectralGraphFilterGL`,
  `Papers.arxiv_2504_06364.spectralFilterPolyCoeffs`,
  `Papers.arxiv_2504_06364.polyGraphFilter_eq_spectralGraphFilterGL`,
  `Papers.arxiv_2504_06364.polyGraphFilterOne_eq_spectralGraphFilterGL`,
  `Papers.arxiv_2504_06364.spectralGraphFilterGL_eq_polyGraphFilter`,
  `Papers.arxiv_2504_06364.polyGraphFilter_eq_spectralGraphFilter`,
  `Papers.arxiv_2504_06364.spectralGraphFilter_eq_polyGraphFilter`,
  `Papers.arxiv_2504_06364.exists_polyGraphFilter_eq_spectralGraphFilter`,
  `Papers.arxiv_2504_06364.posSemidef_spectralGraphFilter`,
  `Papers.arxiv_2504_06364.posSemidef_polyGraphFilter`,
  `Papers.arxiv_2504_06364.posSemidef_polyGraphFilter_laplacian`,
  `Papers.arxiv_2504_06364.graphKernel_asymmetric_and_filter_witness`.

## Source correspondence

- `final.tex` (`arXiv:2504.06364v2`):
  - Section 3.6 (Eqs. (6)–(7), lines 428–478).
  - Section 5.3 (`Sepsis_dynamic_graphs_fixed_t.pdf`, lines 859–886).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06364

open scoped Matrix

/-! ### 1. Graph Conditional Intensity and Temporal-Graph Kernels -/

section GraphIntensityAndKernel

/-- Conditional intensity $\lambda(t, v) = \mu + \sum_{j : t_j < t} k(t, t_j, v, v_j)$ for a
point process defined over vertices `v : V`. -/
def graphConditionalIntensity {V ι : Type*} [Fintype ι]
    (μ : ℝ) (k : ℝ → ℝ → V → V → ℝ) (events : ι → ℝ × V) (t : ℝ) (v : V) : ℝ :=
  μ + ∑ j ∈ Finset.univ.filter (fun j ↦ (events j).1 < t), k t (events j).1 v (events j).2

/-- Definitional unfolding of `graphConditionalIntensity`. -/
theorem graphConditionalIntensity_def {V ι : Type*} [Fintype ι]
    (μ : ℝ) (k : ℝ → ℝ → V → V → ℝ) (events : ι → ℝ × V) :
    graphConditionalIntensity μ k events = fun t v ↦
      μ + ∑ j ∈ Finset.univ.filter (fun j ↦ (events j).1 < t),
        k t (events j).1 v (events j).2 := by
  rfl

/-- Pointwise evaluation of `graphConditionalIntensity`. -/
@[simp, grind =]
theorem graphConditionalIntensity_apply {V ι : Type*} [Fintype ι]
    (μ : ℝ) (k : ℝ → ℝ → V → V → ℝ) (events : ι → ℝ × V) (t : ℝ) (v : V) :
    graphConditionalIntensity μ k events t v =
      μ + ∑ j ∈ Finset.univ.filter (fun j ↦ (events j).1 < t),
        k t (events j).1 v (events j).2 := by
  rfl

/-- Decoupled stationary graph influence kernel $k(t, t', v, v') = a_{v, v'} f(t - t')$. -/
def decoupledGraphKernel {V : Type*} (a : V → V → ℝ) (f : ℝ → ℝ)
    (t t' : ℝ) (v v' : V) : ℝ :=
  a v v' * f (t - t')

/-- Definitional unfolding of `decoupledGraphKernel`. -/
theorem decoupledGraphKernel_def {V : Type*} (a : V → V → ℝ) (f : ℝ → ℝ) :
    decoupledGraphKernel a f = fun t t' v v' ↦ a v v' * f (t - t') := by
  rfl

/-- Pointwise evaluation of `decoupledGraphKernel`. -/
@[simp, grind =]
theorem decoupledGraphKernel_apply {V : Type*} (a : V → V → ℝ) (f : ℝ → ℝ)
    (t t' : ℝ) (v v' : V) :
    decoupledGraphKernel a f t t' v v' = a v v' * f (t - t') := by
  rfl

/-- Temporal-graph decomposed influence kernel
$k(t, t', v, v') = \sum_{r=1}^R \sum_{l=1}^L \alpha_{rl} \psi_l(t') \varphi_l(t - t') B_r(v', v)$.
-/
def temporalGraphKernel {V : Type*} {L R : ℕ}
    (α : Fin R → Fin L → ℝ) (ψ φ : Fin L → ℝ → ℝ) (B : Fin R → Matrix V V ℝ)
    (t t' : ℝ) (v v' : V) : ℝ :=
  ∑ r : Fin R, ∑ l : Fin L, α r l * ψ l t' * φ l (t - t') * B r v' v

/-- Definitional unfolding of `temporalGraphKernel`. -/
theorem temporalGraphKernel_def {V : Type*} {L R : ℕ}
    (α : Fin R → Fin L → ℝ) (ψ φ : Fin L → ℝ → ℝ) (B : Fin R → Matrix V V ℝ) :
    temporalGraphKernel α ψ φ B = fun t t' v v' ↦
      ∑ r : Fin R, ∑ l : Fin L, α r l * ψ l t' * φ l (t - t') * B r v' v := by
  rfl

/-- Pointwise evaluation of `temporalGraphKernel`. -/
@[simp, grind =]
theorem temporalGraphKernel_apply {V : Type*} {L R : ℕ}
    (α : Fin R → Fin L → ℝ) (ψ φ : Fin L → ℝ → ℝ) (B : Fin R → Matrix V V ℝ)
    (t t' : ℝ) (v v' : V) :
    temporalGraphKernel α ψ φ B t t' v v' =
      ∑ r : Fin R, ∑ l : Fin L, α r l * ψ l t' * φ l (t - t') * B r v' v := by
  rfl

/-- Every decoupled stationary graph kernel `decoupledGraphKernel a f` is a rank-`1`
`temporalGraphKernel` with constant source temporal basis `1` and transpose filter matrix. -/
theorem decoupledGraphKernel_eq_temporalGraphKernel {V : Type*} (a : V → V → ℝ) (f : ℝ → ℝ)
    (t t' : ℝ) (v v' : V) :
    decoupledGraphKernel a f t t' v v' =
      temporalGraphKernel (L := 1) (R := 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ f)
        (fun _ ↦ Matrix.of fun u w ↦ a w u) t t' v v' := by
  simp [decoupledGraphKernel_apply, temporalGraphKernel_apply, mul_comm]

end GraphIntensityAndKernel

/-! ### 2. Graph Convolution, Laplacians, and Spectral / Polynomial Filters -/

section GraphFilters

/-- Graph convolution $x \ast B = B x$ applying a localized graph filter matrix $B$ to a graph
signal $x : V \to \mathbb{R}$. -/
def graphConv {V : Type*} [Fintype V] (B : Matrix V V ℝ) (x : V → ℝ) : V → ℝ :=
  B *ᵥ x

/-- Definitional unfolding of `graphConv`. -/
theorem graphConv_def {V : Type*} [Fintype V] (B : Matrix V V ℝ) (x : V → ℝ) :
    graphConv B x = B *ᵥ x := by
  rfl

/-- Pointwise evaluation of `graphConv`. -/
@[simp, grind =]
theorem graphConv_apply {V : Type*} [Fintype V] (B : Matrix V V ℝ) (x : V → ℝ) (v : V) :
    graphConv B x v = (B *ᵥ x) v := by
  rfl

/-- Single GNN propagation layer $\sigma(\Theta x)$ applying a linear operator / localized graph
filter $\Theta \in \mathbb{R}^{V \times V}$ followed by a pointwise nonlinearity
$\sigma : \mathbb{R} \to \mathbb{R}$ (Section 3.6, line 465). -/
def gnnLayer {V : Type*} [Fintype V] (Θ : Matrix V V ℝ) (σ : ℝ → ℝ) (x : V → ℝ) : V → ℝ :=
  fun v ↦ σ ((Θ *ᵥ x) v)

/-- Definitional unfolding of `gnnLayer`. -/
theorem gnnLayer_def {V : Type*} [Fintype V] (Θ : Matrix V V ℝ) (σ : ℝ → ℝ) (x : V → ℝ) :
    gnnLayer Θ σ x = fun v ↦ σ ((Θ *ᵥ x) v) := by
  rfl

/-- Pointwise evaluation of `gnnLayer`. -/
@[simp, grind =]
theorem gnnLayer_apply {V : Type*} [Fintype V] (Θ : Matrix V V ℝ) (σ : ℝ → ℝ) (x : V → ℝ)
    (v : V) :
    gnnLayer Θ σ x v = σ ((Θ *ᵥ x) v) := by
  rfl

/-- When the weight matrix $\Theta = B$ is a localized graph filter, `gnnLayer B σ x` equals
pointwise post-composition of $\sigma$ with graph convolution `graphConv B x`. -/
theorem gnnLayer_eq_comp_graphConv {V : Type*} [Fintype V] (B : Matrix V V ℝ) (σ : ℝ → ℝ)
    (x : V → ℝ) :
    gnnLayer B σ x = σ ∘ graphConv B x := by
  rfl

/-- Definitional relation $L = D - A$ for the graph Laplacian of a finite simple graph. -/
theorem graphLaplacian_eq_deg_sub_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ = G.degMatrix ℝ - G.adjMatrix ℝ := by
  rfl

/-- The real graph Laplacian `G.lapMatrix ℝ` of any finite simple graph is positive
semidefinite. -/
theorem graphLaplacian_posSemidef {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.lapMatrix ℝ).PosSemidef :=
  G.posSemidef_lapMatrix ℝ

/-- Quadratic form identity for the graph Laplacian:
$x^{\top} L x = \frac{1}{2} \sum_{i \sim j} (x_i - x_j)^2$. -/
theorem graphLaplacian_quadForm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    star x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [star_trivial, ← Matrix.toLinearMap₂'_apply' (T := ℝ),
    G.lapMatrix_toLinearMap₂' ℝ]

/-- Nonnegativity of the graph Laplacian quadratic form $x^{\top} L x \ge 0$. -/
theorem graphLaplacian_quadForm_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    0 ≤ star x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) :=
  (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x

/-- Conservation (zero total sum) of the graph Laplacian action: $\sum_{v \in V} (L x)_v = 0$. -/
theorem graphLaplacian_sum_mulVec_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    ∑ v : V, (G.lapMatrix ℝ *ᵥ x) v = 0 := by
  have h1 : ∑ v : V, (G.lapMatrix ℝ *ᵥ x) v = 1 ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    simp [dotProduct]
  rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq,
    G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]

/-- Algebraic polynomial graph filter $B = \sum_{j=0}^{J-1} h_j S^j$ built from powers of a graph
shift operator $S$. -/
def polyGraphFilter {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (S : Matrix V V ℝ) (h : Fin J → ℝ) : Matrix V V ℝ :=
  ∑ j : Fin J, h j • S ^ (j : ℕ)

/-- Definitional unfolding of `polyGraphFilter`. -/
theorem polyGraphFilter_def {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (S : Matrix V V ℝ) (h : Fin J → ℝ) :
    polyGraphFilter S h = ∑ j : Fin J, h j • S ^ (j : ℕ) := by
  rfl

/-- Pointwise evaluation of `polyGraphFilter`. -/
@[simp, grind =]
theorem polyGraphFilter_apply {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (S : Matrix V V ℝ) (h : Fin J → ℝ) (u v : V) :
    polyGraphFilter S h u v = ∑ j : Fin J, h j * (S ^ (j : ℕ)) u v := by
  simp only [polyGraphFilter, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- One-indexed algebraic polynomial graph filter $B = \sum_{j=1}^{J} h_j S^j$ matching
`x * B = \sum_{j=1}^J h_j S^j x` in Section 3.6. -/
def polyGraphFilterOne {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (S : Matrix V V ℝ) (h : Fin J → ℝ) : Matrix V V ℝ :=
  ∑ j : Fin J, h j • S ^ ((j : ℕ) + 1)

/-- Definitional unfolding of `polyGraphFilterOne`. -/
theorem polyGraphFilterOne_def {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (S : Matrix V V ℝ) (h : Fin J → ℝ) :
    polyGraphFilterOne S h = ∑ j : Fin J, h j • S ^ ((j : ℕ) + 1) := by
  rfl

/-- Pointwise evaluation of `polyGraphFilterOne`. -/
@[simp, grind =]
theorem polyGraphFilterOne_apply {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (S : Matrix V V ℝ) (h : Fin J → ℝ) (u v : V) :
    polyGraphFilterOne S h u v = ∑ j : Fin J, h j * (S ^ ((j : ℕ) + 1)) u v := by
  simp only [polyGraphFilterOne, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Every one-indexed filter `polyGraphFilterOne S h` equals `polyGraphFilter S` with zero
constant coefficient `Fin.cons 0 h`. -/
theorem polyGraphFilterOne_eq_polyGraphFilter {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (S : Matrix V V ℝ) (h : Fin J → ℝ) :
    polyGraphFilterOne S h = polyGraphFilter S (Fin.cons 0 h) := by
  rw [polyGraphFilterOne_def, polyGraphFilter_def, Fin.sum_univ_succ]
  simp

/-- General invertible spectral graph filter $B = U \, \mathrm{diag}(f) \, U^{-1}$ for an
invertible eigenbasis matrix $U \in \mathrm{GL}(V, \mathbb{R})$. -/
def spectralGraphFilterGL {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.GeneralLinearGroup V ℝ) (f : V → ℝ) : Matrix V V ℝ :=
  (U : Matrix V V ℝ) * Matrix.diagonal f * ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ)

/-- Definitional unfolding of `spectralGraphFilterGL`. -/
theorem spectralGraphFilterGL_def {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.GeneralLinearGroup V ℝ) (f : V → ℝ) :
    spectralGraphFilterGL U f =
      (U : Matrix V V ℝ) * Matrix.diagonal f *
        ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ) := by
  rfl

/-- Pointwise evaluation of `spectralGraphFilterGL`. -/
@[simp, grind =]
theorem spectralGraphFilterGL_apply {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.GeneralLinearGroup V ℝ) (f : V → ℝ) (u v : V) :
    spectralGraphFilterGL U f u v =
      ((U : Matrix V V ℝ) * Matrix.diagonal f *
        ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ)) u v := by
  rfl

/-- Orthogonal spectral graph filter $B = U \, \mathrm{diag}(f) \, U^{\top}$ defined via an
orthogonal eigenbasis $U \in \mathrm{O}(V)$ and frequency response $f : V \to \mathbb{R}$. -/
def spectralGraphFilter {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (f : V → ℝ) : Matrix V V ℝ :=
  (U : Matrix V V ℝ) * Matrix.diagonal f * star (U : Matrix V V ℝ)

/-- Definitional unfolding of `spectralGraphFilter`. -/
theorem spectralGraphFilter_def {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (f : V → ℝ) :
    spectralGraphFilter U f = (U : Matrix V V ℝ) * Matrix.diagonal f * star (U : Matrix V V ℝ) := by
  rfl

/-- Pointwise evaluation of `spectralGraphFilter`. -/
@[simp, grind =]
theorem spectralGraphFilter_apply {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (f : V → ℝ) (u v : V) :
    spectralGraphFilter U f u v =
      ((U : Matrix V V ℝ) * Matrix.diagonal f * star (U : Matrix V V ℝ)) u v := by
  rfl

/-- Canonical embedding of an orthogonal matrix `U : Matrix.unitaryGroup V ℝ` into `GL V ℝ`. -/
def unitaryToGL {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) : Matrix.GeneralLinearGroup V ℝ :=
  ⟨(U : Matrix V V ℝ), star (U : Matrix V V ℝ),
    Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩

/-- Embedding an orthogonal eigenbasis $U \in \mathrm{O}(V)$ into $\mathrm{GL}(V, \mathbb{R})$
shows `spectralGraphFilterGL` specializes to `spectralGraphFilter`. -/
theorem spectralGraphFilterGL_of_unitary {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (f : V → ℝ) :
    spectralGraphFilterGL (unitaryToGL U) f = spectralGraphFilter U f := by
  rfl

/-- Orthogonal graph Fourier transform matrices preserve Euclidean $\ell^2$ norms on
`EuclideanSpace ℝ V`. -/
theorem unitary_toEuclideanLin_norm {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (x : EuclideanSpace ℝ V) :
    ‖(U : Matrix V V ℝ).toEuclideanLin x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ V),
    ← @real_inner_self_eq_norm_sq (EuclideanSpace ℝ V)]
  simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm ((U : Matrix V V ℝ) *ᵥ x.ofLp), Matrix.dotProduct_mulVec,
    Matrix.star_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Matrix.vecMul_one, dotProduct_comm]

private lemma gl_conj_diagonal_pow {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.GeneralLinearGroup V ℝ) (lam : V → ℝ) (n : ℕ) :
    ((U : Matrix V V ℝ) * Matrix.diagonal lam *
        ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ)) ^ n =
      (U : Matrix V V ℝ) * Matrix.diagonal (fun k ↦ lam k ^ n) *
        ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ) := by
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
    exact (Units.mul_inv U).symm
  | succ n ih =>
    rw [pow_succ, ih]
    have hUinv : ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ) * (U : Matrix V V ℝ) = 1 :=
      Units.inv_mul U
    calc
      ((U : Matrix V V ℝ) * Matrix.diagonal (fun k ↦ lam k ^ n) *
          ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ)) *
          ((U : Matrix V V ℝ) * Matrix.diagonal lam *
            ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ))
        = (U : Matrix V V ℝ) * Matrix.diagonal (fun k ↦ lam k ^ n) *
            (((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ) * (U : Matrix V V ℝ)) *
            Matrix.diagonal lam * ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix V V ℝ) * (Matrix.diagonal (fun k ↦ lam k ^ n) * Matrix.diagonal lam) *
            ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ) := by
          rw [hUinv, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix V V ℝ) * Matrix.diagonal (fun k ↦ lam k ^ (n + 1)) *
            ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ) := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_succ]

private lemma unitary_conj_diagonal_pow {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (lam : V → ℝ) (n : ℕ) :
    ((U : Matrix V V ℝ) * Matrix.diagonal lam * star (U : Matrix V V ℝ)) ^ n =
      (U : Matrix V V ℝ) * Matrix.diagonal (fun k ↦ lam k ^ n) * star (U : Matrix V V ℝ) :=
  gl_conj_diagonal_pow (unitaryToGL U) lam n

/-- Algebraic-to-spectral equivalence in $\mathrm{GL}(V, \mathbb{R})$: when
$S = U \, \mathrm{diag}(\lambda) \, U^{-1}$, the polynomial filter $\sum_{j=0}^{J-1} h_j S^j$
equals the spectral filter `spectralGraphFilterGL U (fun k ↦ ∑ j, h j * lam k ^ j)`. -/
theorem polyGraphFilter_eq_spectralGraphFilterGL {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (U : Matrix.GeneralLinearGroup V ℝ) (S : Matrix V V ℝ) (lam : V → ℝ) (h : Fin J → ℝ)
    (hS : S = (U : Matrix V V ℝ) * Matrix.diagonal lam *
      ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ)) :
    polyGraphFilter S h =
      spectralGraphFilterGL U (fun k ↦ ∑ j : Fin J, h j * lam k ^ (j : ℕ)) := by
  subst hS
  rw [polyGraphFilter_def, spectralGraphFilterGL_def]
  simp_rw [gl_conj_diagonal_pow]
  have hterm : ∀ j : Fin J,
      h j • ((U : Matrix V V ℝ) * Matrix.diagonal (fun k ↦ lam k ^ (j : ℕ)) *
        ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ)) =
      (U : Matrix V V ℝ) * Matrix.diagonal (fun k ↦ h j * lam k ^ (j : ℕ)) *
        ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ) := by
    intro j
    rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
    rfl
  simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2
  ext u v
  by_cases huv : u = v <;> simp [Matrix.sum_apply, huv]

/-- One-indexed polynomial filter equivalence in $\mathrm{GL}(V, \mathbb{R})$: for
$S = U\,\mathrm{diag}(\lambda)\,U^{-1}$, $\sum_{j=1}^J h_j S^j$ equals
`spectralGraphFilterGL U (fun k ↦ ∑ j, h j * lam k ^ (j + 1))`. -/
theorem polyGraphFilterOne_eq_spectralGraphFilterGL {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (U : Matrix.GeneralLinearGroup V ℝ) (S : Matrix V V ℝ) (lam : V → ℝ) (h : Fin J → ℝ)
    (hS : S = (U : Matrix V V ℝ) * Matrix.diagonal lam *
      ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ)) :
    polyGraphFilterOne S h =
      spectralGraphFilterGL U (fun k ↦ ∑ j : Fin J, h j * lam k ^ ((j : ℕ) + 1)) := by
  rw [polyGraphFilterOne_eq_polyGraphFilter,
    polyGraphFilter_eq_spectralGraphFilterGL U S lam (Fin.cons 0 h) hS]
  congr 1
  ext k
  rw [Fin.sum_univ_succ]
  simp

/-- Algebraic-to-spectral equivalence for orthogonal eigenbases $U \in \mathrm{O}(V)$. -/
theorem polyGraphFilter_eq_spectralGraphFilter {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (U : Matrix.unitaryGroup V ℝ) (S : Matrix V V ℝ) (lam : V → ℝ) (h : Fin J → ℝ)
    (hS : S = (U : Matrix V V ℝ) * Matrix.diagonal lam * star (U : Matrix V V ℝ)) :
    polyGraphFilter S h = spectralGraphFilter U (fun k ↦ ∑ j : Fin J, h j * lam k ^ (j : ℕ)) :=
  polyGraphFilter_eq_spectralGraphFilterGL (unitaryToGL U) S lam h hS

/-- Explicit polynomial filter coefficients constructed via Lagrange interpolation of frequency
response `f` at distinct eigenvalues `lam`. -/
def spectralFilterPolyCoeffs {V : Type*} [Fintype V] [DecidableEq V]
    (lam f : V → ℝ) : Fin (Fintype.card V) → ℝ :=
  fun j ↦ (Lagrange.interpolate Finset.univ lam f).coeff j.val

/-- Definitional unfolding of `spectralFilterPolyCoeffs`. -/
theorem spectralFilterPolyCoeffs_def {V : Type*} [Fintype V] [DecidableEq V]
    (lam f : V → ℝ) :
    spectralFilterPolyCoeffs lam f =
      fun j ↦ (Lagrange.interpolate Finset.univ lam f).coeff j.val := by
  rfl

/-- Pointwise evaluation of `spectralFilterPolyCoeffs`. -/
@[simp, grind =]
theorem spectralFilterPolyCoeffs_apply {V : Type*} [Fintype V] [DecidableEq V]
    (lam f : V → ℝ) (j : Fin (Fintype.card V)) :
    spectralFilterPolyCoeffs lam f j =
      (Lagrange.interpolate Finset.univ lam f).coeff j.val := by
  rfl

private lemma poly_eval_eq_sum_fin_of_degree_lt {N : ℕ}
    {P : Polynomial ℝ} (hdeg : P.degree < N) (x : ℝ) :
    P.eval x = ∑ j : Fin N, P.coeff j.val * x ^ j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ P.coeff j * x ^ j),
    Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    rw [Finset.mem_range, ← Nat.cast_lt (α := WithBot ℕ)]
    exact lt_of_le_of_lt (Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hj)) hdeg
  · intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj, zero_mul]

/-- Spectral-to-algebraic equivalence in $\mathrm{GL}(V, \mathbb{R})$: when the eigenvalues `lam`
of $S = U \, \mathrm{diag}(\lambda) \, U^{-1}$ are pairwise distinct, every spectral filter equals
the Lagrange-interpolated polynomial filter `polyGraphFilter S (spectralFilterPolyCoeffs lam f)`.
-/
theorem spectralGraphFilterGL_eq_polyGraphFilter {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.GeneralLinearGroup V ℝ) (S : Matrix V V ℝ) (lam f : V → ℝ)
    (hlam : Function.Injective lam)
    (hS : S = (U : Matrix V V ℝ) * Matrix.diagonal lam *
      ((U⁻¹ : Matrix.GeneralLinearGroup V ℝ) : Matrix V V ℝ)) :
    spectralGraphFilterGL U f = polyGraphFilter S (spectralFilterPolyCoeffs lam f) := by
  have hfreq : (fun k ↦ ∑ j : Fin (Fintype.card V),
      spectralFilterPolyCoeffs lam f j * lam k ^ (j : ℕ)) = f := by
    ext k
    have hdeg : (Lagrange.interpolate Finset.univ lam f).degree < Fintype.card V :=
      Finset.card_univ (α := V) ▸ Lagrange.degree_interpolate_lt f hlam.injOn
    simp only [spectralFilterPolyCoeffs_apply]
    rw [← poly_eval_eq_sum_fin_of_degree_lt hdeg (lam k)]
    exact Lagrange.eval_interpolate_at_node f hlam.injOn (Finset.mem_univ k)
  rw [polyGraphFilter_eq_spectralGraphFilterGL U S lam (spectralFilterPolyCoeffs lam f) hS, hfreq]

/-- Spectral-to-algebraic equivalence for orthogonal eigenbases $U \in \mathrm{O}(V)$. -/
theorem spectralGraphFilter_eq_polyGraphFilter {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (S : Matrix V V ℝ) (lam f : V → ℝ)
    (hlam : Function.Injective lam)
    (hS : S = (U : Matrix V V ℝ) * Matrix.diagonal lam * star (U : Matrix V V ℝ)) :
    spectralGraphFilter U f = polyGraphFilter S (spectralFilterPolyCoeffs lam f) :=
  spectralGraphFilterGL_eq_polyGraphFilter (unitaryToGL U) S lam f hlam hS

/-- Existential form of `spectralGraphFilter_eq_polyGraphFilter`. -/
theorem exists_polyGraphFilter_eq_spectralGraphFilter {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (S : Matrix V V ℝ) (lam f : V → ℝ)
    (hlam : Function.Injective lam)
    (hS : S = (U : Matrix V V ℝ) * Matrix.diagonal lam * star (U : Matrix V V ℝ)) :
    ∃ h : Fin (Fintype.card V) → ℝ, spectralGraphFilter U f = polyGraphFilter S h :=
  ⟨spectralFilterPolyCoeffs lam f, spectralGraphFilter_eq_polyGraphFilter U S lam f hlam hS⟩

/-- Every real symmetric (Hermitian) graph matrix `S` admits the orthogonal spectral
decomposition `S = U * Matrix.diagonal lam * star U`. -/
theorem isHermitian_spectral_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {S : Matrix V V ℝ} (hS : S.IsHermitian) :
    S = (hS.eigenvectorUnitary : Matrix V V ℝ) * Matrix.diagonal hS.eigenvalues *
      star (hS.eigenvectorUnitary : Matrix V V ℝ) := by
  have hspec := hS.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hspec

/-- Spectral filter representation of a polynomial filter in a real symmetric graph matrix
`S`. -/
theorem polyGraphFilter_isHermitian_eq_spectral {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    {S : Matrix V V ℝ} (hS : S.IsHermitian) (h : Fin J → ℝ) :
    polyGraphFilter S h =
      spectralGraphFilter hS.eigenvectorUnitary
        (fun k ↦ ∑ j : Fin J, h j * hS.eigenvalues k ^ (j : ℕ)) :=
  polyGraphFilter_eq_spectralGraphFilter hS.eigenvectorUnitary S hS.eigenvalues h
    (isHermitian_spectral_decomp hS)

/-- Polynomial filter representation via Lagrange interpolation for any spectral filter on the
eigenbasis of a real symmetric graph matrix `S` with simple spectrum. -/
theorem spectralGraphFilter_isHermitian_eq_poly {V : Type*} [Fintype V] [DecidableEq V]
    {S : Matrix V V ℝ} (hS : S.IsHermitian) (hSimple : Function.Injective hS.eigenvalues)
    (f : V → ℝ) :
    spectralGraphFilter hS.eigenvectorUnitary f =
      polyGraphFilter S (spectralFilterPolyCoeffs hS.eigenvalues f) :=
  spectralGraphFilter_eq_polyGraphFilter hS.eigenvectorUnitary S hS.eigenvalues f hSimple
    (isHermitian_spectral_decomp hS)

/-- A spectral graph filter with nonnegative frequency response `∀ k, 0 ≤ f k` is positive
semidefinite. -/
theorem posSemidef_spectralGraphFilter {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix.unitaryGroup V ℝ) (f : V → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (spectralGraphFilter U f).PosSemidef := by
  rw [spectralGraphFilter_def, Matrix.star_eq_conjTranspose]
  exact (Matrix.PosSemidef.diagonal hf).mul_mul_conjTranspose_same (U : Matrix V V ℝ)

/-- A polynomial graph filter with nonnegative coefficients applied to any positive semidefinite
matrix `S` is positive semidefinite. -/
theorem posSemidef_polyGraphFilter {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (h : Fin J → ℝ) (hh : ∀ j, 0 ≤ h j) :
    (polyGraphFilter S h).PosSemidef := by
  rw [polyGraphFilter_def]
  exact Matrix.posSemidef_sum Finset.univ fun j _ ↦ (hS.pow (j : ℕ)).smul (hh j)

/-- A polynomial graph filter with nonnegative coefficients applied to the graph Laplacian
`G.lapMatrix ℝ` is positive semidefinite. -/
theorem posSemidef_polyGraphFilter_laplacian {V : Type*} [Fintype V] [DecidableEq V] {J : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : Fin J → ℝ) (hh : ∀ j, 0 ≤ h j) :
    (polyGraphFilter (G.lapMatrix ℝ) h).PosSemidef :=
  posSemidef_polyGraphFilter (G.posSemidef_lapMatrix ℝ) h hh

end GraphFilters

/-! ### 3. Concrete Asymmetric Graph Kernel Witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 3` (`SimpleGraph.pathGraph 3`): exhibits the explicit
orthogonal eigen-decomposition of the 3-node path Laplacian with simple spectrum `{0, 1, 3}`,
positive semidefiniteness and spectral equivalence of polynomial and Lagrange-interpolated graph
filters, and an asymmetric directed temporal-graph influence kernel `k` with both excitatory and
inhibitory directional interactions (`k 24 23 0 1 < 0 < k 24 23 1 0`). -/
theorem graphKernel_asymmetric_and_filter_witness :
    ∃ (U : Matrix.unitaryGroup (Fin 3) ℝ) (lam f : Fin 3 → ℝ)
      (hPoly : Fin 2 → ℝ) (hLag : Fin (Fintype.card (Fin 3)) → ℝ)
      (k : ℝ → ℝ → Fin 3 → Fin 3 → ℝ),
      let L := (SimpleGraph.pathGraph 3).lapMatrix ℝ
      Function.Injective lam ∧
      L = (U : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal lam *
        star (U : Matrix (Fin 3) (Fin 3) ℝ) ∧
      (polyGraphFilter L hPoly).PosSemidef ∧
      polyGraphFilter L hPoly =
        spectralGraphFilter U (fun m ↦ ∑ j : Fin 2, hPoly j * lam m ^ (j : ℕ)) ∧
      (spectralGraphFilter U f).PosSemidef ∧
      spectralGraphFilter U f = polyGraphFilter L hLag ∧
      k 24 23 0 1 ≠ k 24 23 1 0 ∧
      k 24 23 0 1 < 0 ∧
      0 < k 24 23 1 0 := by
  let a : ℝ := (Real.sqrt 2)⁻¹
  let b : ℝ := (Real.sqrt 3)⁻¹
  let UMat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => b
    | 0, 1 => a
    | 0, 2 => a * b
    | 1, 0 => b
    | 1, 1 => 0
    | 1, 2 => -2 * a * b
    | 2, 0 => b
    | 2, 1 => -a
    | 2, 2 => a * b
  have ha2 : a ^ 2 = 1 / 2 := by dsimp [a]; norm_num
  have hb2 : b ^ 2 = 1 / 3 := by dsimp [b]; norm_num
  have hU_mem : UMat ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [UMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [ha2, hb2] <;> norm_num
  let U : Matrix.unitaryGroup (Fin 3) ℝ := ⟨UMat, hU_mem⟩
  let lam : Fin 3 → ℝ := ![0, 1, 3]
  have hlam : Function.Injective lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hd0 : ((SimpleGraph.pathGraph 3).degree 0 : ℝ) = 1 := by
    rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_three]
    simp [SimpleGraph.pathGraph_adj]
  have hd1 : ((SimpleGraph.pathGraph 3).degree 1 : ℝ) = 2 := by
    rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_three]
    simp [SimpleGraph.pathGraph_adj]; norm_num
  have hd2 : ((SimpleGraph.pathGraph 3).degree 2 : ℝ) = 1 := by
    rw [SimpleGraph.degree_eq_sum_if_adj, Fin.sum_univ_three]
    simp [SimpleGraph.pathGraph_adj]
  have hL : (SimpleGraph.pathGraph 3).lapMatrix ℝ =
      (U : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal lam *
        star (U : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        hd0, hd1, hd2, SimpleGraph.pathGraph_adj,
        U, UMat, lam, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [ha2, hb2] <;> norm_num
  let hPoly : Fin 2 → ℝ := ![1, 2]
  have hhPoly : ∀ j : Fin 2, 0 ≤ hPoly j := by intro j; fin_cases j <;> norm_num [hPoly]
  let f : Fin 3 → ℝ := ![2, 5, 1]
  have hf : ∀ m : Fin 3, 0 ≤ f m := by intro m; fin_cases m <;> norm_num [f]
  let hLag : Fin (Fintype.card (Fin 3)) → ℝ := spectralFilterPolyCoeffs lam f
  let Bdir : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => -1
    | _, _ => 0
  let B : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![polyGraphFilter ((SimpleGraph.pathGraph 3).lapMatrix ℝ) hPoly, Bdir]
  let α : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 3]
  let ψ : Fin 1 → ℝ → ℝ := fun _ t' ↦ 1 + t' / 24
  let φ : Fin 1 → ℝ → ℝ := fun _ τ ↦ 1 / (1 + τ)
  let k : ℝ → ℝ → Fin 3 → Fin 3 → ℝ := temporalGraphKernel α ψ φ B
  have h1 := posSemidef_polyGraphFilter_laplacian (SimpleGraph.pathGraph 3) hPoly hhPoly
  have h2 := polyGraphFilter_eq_spectralGraphFilter U
    ((SimpleGraph.pathGraph 3).lapMatrix ℝ) lam hPoly hL
  have h3 := posSemidef_spectralGraphFilter U f hf
  have h4 := spectralGraphFilter_eq_polyGraphFilter U
    ((SimpleGraph.pathGraph 3).lapMatrix ℝ) lam f hlam hL
  have h01_val : (polyGraphFilter ((SimpleGraph.pathGraph 3).lapMatrix ℝ) hPoly) 0 1 = -2 := by
    simp [polyGraphFilter_apply, Fin.sum_univ_two, hPoly, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, SimpleGraph.adjMatrix, SimpleGraph.pathGraph_adj]
  have h10_val : (polyGraphFilter ((SimpleGraph.pathGraph 3).lapMatrix ℝ) hPoly) 1 0 = -2 := by
    have hsymL : (polyGraphFilter ((SimpleGraph.pathGraph 3).lapMatrix ℝ) hPoly) 1 0 =
        (polyGraphFilter ((SimpleGraph.pathGraph 3).lapMatrix ℝ) hPoly) 0 1 := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h1.isHermitian.eq 0) 1
    rw [hsymL, h01_val]
  have hk01 : k 24 23 0 1 < 0 := by
    simp only [k, temporalGraphKernel_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, B, Bdir, Matrix.of_apply, α, ψ, φ]
    rw [h10_val]
    norm_num
  have hk10 : 0 < k 24 23 1 0 := by
    simp only [k, temporalGraphKernel_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, B, Bdir, Matrix.of_apply, α, ψ, φ]
    rw [h01_val]
    norm_num
  exact ⟨U, lam, f, hPoly, hLag, k, hlam, hL, h1, h2, h3, h4, ne_of_lt (lt_trans hk01 hk10),
    hk01, hk10⟩

end Witnesses

end Papers.arxiv_2504_06364
