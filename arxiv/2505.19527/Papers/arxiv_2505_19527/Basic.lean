module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Djameleddine Belgoumri, Mohamed
   Reda Bouadjenek, Hakim Hacid, Imran Razzak, Sunil Aryal, "Rolling Ball Optimizer: Learning by
   ironing out loss landscape wrinkles", arXiv:2505.19527 (v3),
   https://arxiv.org/abs/2505.19527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.OrderClosed

/-!
# Basic Carriers, Graph Geometry, and Metric Preliminaries for RBO

This module defines the Euclidean ambient carriers, loss-landscape graphs, epigraphs, and
Hausdorff-thickening characterizations used in the Rolling Ball Optimizer (RBO) analysis of
`arXiv:2505.19527v3` under standard Lean axioms.

## Main declarations

- `euclidProdEquiv`: canonical linear isometry equivalence between
  `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)` and `EuclideanSpace ℝ (Fin (d + 1))`.
- `graphPt`, `paramProj`, `heightProj`: canonical `(θ, y)` embedding into `ℝ^(d + 1)` and its
  coordinate projections, with exact norm-squared, inner-product, and distance identities.
- `graph`, `epigraph`, `graphHomeomorph`: graph `Γ = {(θ, f θ)}` and closed epigraph `epi(f)` in
  `ℝ^(d + 1)`, together with the canonical homeomorphism `ℝ^d ≃ₜ graph f`.
- `hausdorffDist_le_iff_subset_thickening`, `hausdorffEDist_graph_lt_top_iff`: characterizations
  of `Metric.hausdorffDist` and finite `Metric.hausdorffEDist` via mutual `ε`-thickenings.

## Source correspondence

- `rolling-ball.tex`: loss-landscape graph `\Gamma`
  (`\label{sec:rbo}`).
- `analysis.tex`: `\label{sub:notation}` (balls, spheres, tubular
  neighborhoods, and Hausdorff distance).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2505_19527

section EuclideanProduct

variable (d : ℕ)

/-- Canonical linear isometry equivalence identifying the $L^2$-product
`WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)` with `EuclideanSpace ℝ (Fin (d + 1))` by appending
the vertical coordinate at index `Fin.last d`. -/
noncomputable def euclidProdEquiv :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2)
  invFun x :=
    WithLp.toLp 2 (WithLp.toLp 2 (Fin.init (WithLp.ofLp x)), WithLp.ofLp x (Fin.last d))
  left_inv p := by
    rcases p with ⟨⟨θ, y⟩⟩
    apply WithLp.ofLp_injective
    ext1
    · apply WithLp.ofLp_injective
      ext i
      simp [Fin.init_def]
    · simp
  right_inv x := by
    ext i
    simp [Fin.snoc_init_self]
  map_add' p q := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' p := by
    rcases p with ⟨⟨θ, y⟩⟩
    change ‖WithLp.toLp 2 (Fin.snoc (WithLp.ofLp θ) y : Fin (d + 1) → ℝ)‖ =
      ‖WithLp.toLp 2 (θ, y)‖
    have h1 : ‖WithLp.toLp 2 (Fin.snoc (WithLp.ofLp θ) y : Fin (d + 1) → ℝ)‖ ^ 2 =
        ‖WithLp.toLp 2 (θ, y)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- Evaluation formula for `euclidProdEquiv`. -/
theorem euclidProdEquiv_apply (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    euclidProdEquiv d p =
      WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (WithLp.ofLp p).1) (WithLp.ofLp p).2) :=
  rfl

/-- Parameter-space continuous linear projection `(θ, y) ↦ θ` on `ℝ^(d + 1)`. -/
noncomputable def paramProj : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    (euclidProdEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Height continuous linear projection `(θ, y) ↦ y` onto the last coordinate of `ℝ^(d + 1)`. -/
noncomputable def heightProj : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
  (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    (euclidProdEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Canonical isometric embedding `(θ, y) ↦ (θ, y) ∈ ℝ^(d + 1)` appending `y` to `θ`. -/
noncomputable def graphPt (θ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  euclidProdEquiv d (WithLp.toLp 2 (θ, y))

variable {d}

/-- Definitional unfolding of `graphPt`. -/
theorem graphPt_def (θ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    graphPt d θ y = euclidProdEquiv d (WithLp.toLp 2 (θ, y)) :=
  rfl

/-- `paramProj` recovers the horizontal component of `graphPt`. -/
@[simp]
theorem paramProj_graphPt (θ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    paramProj d (graphPt d θ y) = θ := by
  simp [paramProj, graphPt]

/-- `heightProj` recovers the vertical component of `graphPt`. -/
@[simp]
theorem heightProj_graphPt (θ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    heightProj d (graphPt d θ y) = y := by
  simp [heightProj, graphPt]

/-- Every point of `ℝ^(d + 1)` decomposes into its parameter and height projections. -/
@[simp]
theorem graphPt_paramProj_heightProj (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphPt d (paramProj d x) (heightProj d x) = x := by
  simp only [graphPt, paramProj, heightProj, ContinuousLinearMap.coe_comp,
    Function.comp_apply, WithLp.fstL_apply, WithLp.sndL_apply]
  exact (euclidProdEquiv d).apply_symm_apply x

/-- Coordinate evaluation of `graphPt` on the first `d` indices. -/
@[simp]
theorem graphPt_castSucc (θ : EuclideanSpace ℝ (Fin d)) (y : ℝ) (i : Fin d) :
    graphPt d θ y i.castSucc = θ i := by
  simp [graphPt, euclidProdEquiv]

/-- Coordinate evaluation of `graphPt` at the last index `Fin.last d`. -/
@[simp]
theorem graphPt_last (θ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    graphPt d θ y (Fin.last d) = y := by
  simp [graphPt, euclidProdEquiv]

/-- Componentwise addition of `graphPt`. -/
@[simp]
theorem graphPt_add (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : ℝ) :
    graphPt d (θ₁ + θ₂) (y₁ + y₂) = graphPt d θ₁ y₁ + graphPt d θ₂ y₂ :=
  (euclidProdEquiv d).map_add (WithLp.toLp 2 (θ₁, y₁)) (WithLp.toLp 2 (θ₂, y₂))

/-- Componentwise subtraction of `graphPt`. -/
@[simp]
theorem graphPt_sub (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : ℝ) :
    graphPt d (θ₁ - θ₂) (y₁ - y₂) = graphPt d θ₁ y₁ - graphPt d θ₂ y₂ :=
  (euclidProdEquiv d).map_sub (WithLp.toLp 2 (θ₁, y₁)) (WithLp.toLp 2 (θ₂, y₂))

/-- Scalar multiplication of `graphPt`. -/
@[simp]
theorem graphPt_smul (c : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    graphPt d (c • θ) (c * y) = c • graphPt d θ y :=
  (euclidProdEquiv d).map_smul c (WithLp.toLp 2 (θ, y))

/-- Zero preservation of `graphPt`. -/
@[simp]
theorem graphPt_zero : graphPt d 0 0 = 0 := by
  simp [graphPt]

/-- Injectivity of `graphPt` in both arguments. -/
theorem graphPt_inj {θ₁ θ₂ : EuclideanSpace ℝ (Fin d)} {y₁ y₂ : ℝ} :
    graphPt d θ₁ y₁ = graphPt d θ₂ y₂ ↔ θ₁ = θ₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hp := congrArg (paramProj d) h
      simpa [paramProj_graphPt] using hp
    · have hh := congrArg (heightProj d) h
      simpa [heightProj_graphPt] using hh
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Euclidean norm-squared decomposition `‖(θ, y)‖² = ‖θ‖² + y²`. -/
theorem norm_sq_graphPt (θ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    ‖graphPt d θ y‖ ^ 2 = ‖θ‖ ^ 2 + y ^ 2 := by
  rw [graphPt, (euclidProdEquiv d).norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp

/-- Norm of a purely vertical vector `(0, y)` in `ℝ^(d + 1)`. -/
theorem norm_graphPt_zero (y : ℝ) : ‖graphPt d 0 y‖ = |y| := by
  have hsq : ‖graphPt d 0 y‖ ^ 2 = |y| ^ 2 := by
    rw [norm_sq_graphPt, norm_zero, zero_pow two_ne_zero, zero_add, sq_abs]
  nlinarith [norm_nonneg (graphPt d 0 y), abs_nonneg y]

/-- Inner product decomposition `⟪(θ₁, y₁), (θ₂, y₂)⟫ = ⟪θ₁, θ₂⟫ + y₁ * y₂`. -/
theorem inner_graphPt (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : ℝ) :
    ⟪graphPt d θ₁ y₁, graphPt d θ₂ y₂⟫_ℝ = ⟪θ₁, θ₂⟫_ℝ + y₁ * y₂ := by
  rw [graphPt, graphPt, (euclidProdEquiv d).inner_map_map, WithLp.prod_inner_apply]
  simp [mul_comm]

/-- Squared Euclidean distance decomposition
`dist (θ₁, y₁) (θ₂, y₂) ^ 2 = dist θ₁ θ₂ ^ 2 + (y₁ - y₂) ^ 2`. -/
theorem dist_sq_graphPt (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : ℝ) :
    dist (graphPt d θ₁ y₁) (graphPt d θ₂ y₂) ^ 2 = dist θ₁ θ₂ ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← graphPt_sub, norm_sq_graphPt]

/-- Distance between two points on the same vertical line `{θ} × ℝ`. -/
theorem dist_graphPt_same (θ : EuclideanSpace ℝ (Fin d)) (y₁ y₂ : ℝ) :
    dist (graphPt d θ y₁) (graphPt d θ y₂) = |y₁ - y₂| := by
  rw [dist_eq_norm, ← graphPt_sub, sub_self, norm_graphPt_zero]

/-- Distance between two points at the same vertical height `y`. -/
theorem dist_graphPt_same_height (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) (y : ℝ) :
    dist (graphPt d θ₁ y) (graphPt d θ₂ y) = dist θ₁ θ₂ := by
  have hsq : dist (graphPt d θ₁ y) (graphPt d θ₂ y) ^ 2 = dist θ₁ θ₂ ^ 2 := by
    rw [dist_sq_graphPt, sub_self, zero_pow two_ne_zero, add_zero]
  nlinarith [dist_nonneg (x := graphPt d θ₁ y) (y := graphPt d θ₂ y),
    dist_nonneg (x := θ₁) (y := θ₂)]

/-- Norm contractivity of `paramProj`. -/
theorem norm_paramProj_le (x : EuclideanSpace ℝ (Fin (d + 1))) : ‖paramProj d x‖ ≤ ‖x‖ := by
  have h := norm_sq_graphPt (paramProj d x) (heightProj d x)
  rw [graphPt_paramProj_heightProj] at h
  have hsq : ‖paramProj d x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (heightProj d x)]
  nlinarith [norm_nonneg (paramProj d x), norm_nonneg x]

/-- Absolute-value contractivity of `heightProj`. -/
theorem abs_heightProj_le (x : EuclideanSpace ℝ (Fin (d + 1))) : |heightProj d x| ≤ ‖x‖ := by
  have h := norm_sq_graphPt (paramProj d x) (heightProj d x)
  rw [graphPt_paramProj_heightProj] at h
  have hsq : |heightProj d x| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg ‖paramProj d x‖]
  nlinarith [abs_nonneg (heightProj d x), norm_nonneg x]

end EuclideanProduct

section GraphsAndEpigraphs

variable {d : ℕ}

/-- The graph `Γ = {(θ, f(θ)) | θ ∈ ℝ^d} ⊂ ℝ^(d + 1)` of a function `f : ℝ^d → ℝ`. -/
def graph (f : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {p | heightProj d p = f (paramProj d p)}

/-- Definitional unfolding of `graph`. -/
theorem graph_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    graph f = {p | heightProj d p = f (paramProj d p)} :=
  rfl

/-- Membership characterization for `graph f`. -/
@[simp]
theorem mem_graph_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin (d + 1))} :
    p ∈ graph f ↔ heightProj d p = f (paramProj d p) :=
  Iff.rfl

/-- Point membership characterization for `(θ, y) ∈ graph f`. -/
theorem graphPt_mem_graph_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {y : ℝ} :
    graphPt d θ y ∈ graph f ↔ y = f θ := by
  simp [graph]

/-- `(θ, f θ)` lies in `graph f` for every `θ`. -/
theorem graphPt_self_mem_graph (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : graphPt d θ (f θ) ∈ graph f := by
  simp

/-- `graph f` equals the range of `θ ↦ (θ, f θ)`. -/
theorem graph_eq_range (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    graph f = Set.range (fun θ ↦ graphPt d θ (f θ)) := by
  ext p
  simp only [mem_graph_iff, Set.mem_range]
  constructor
  · intro hp
    refine ⟨paramProj d p, ?_⟩
    rw [← hp, graphPt_paramProj_heightProj]
  · rintro ⟨θ, rfl⟩
    simp

/-- Slice of `graph g` over a parameter subset `K ⊆ ℝ^d`. -/
theorem graph_inter_paramProj_preimage (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    graph g ∩ paramProj d ⁻¹' K = (fun θ ↦ graphPt d θ (g θ)) '' K := by
  ext p
  simp only [Set.mem_inter_iff, mem_graph_iff, Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨hp, hpK⟩ ↦ ⟨paramProj d p, hpK, by
    conv_rhs => rw [← graphPt_paramProj_heightProj p, hp]⟩,
    fun ⟨θ, hθ, hp⟩ ↦ hp ▸ by simp [hθ]⟩

/-- The graph of any function `f : ℝ^d → ℝ` is nonempty. -/
theorem graph_nonempty (f : EuclideanSpace ℝ (Fin d) → ℝ) : (graph f).Nonempty :=
  ⟨graphPt d 0 (f 0), graphPt_self_mem_graph f 0⟩

/-- The graph of a continuous function `f : ℝ^d → ℝ` is closed in `ℝ^(d + 1)`. -/
theorem isClosed_graph {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IsClosed (graph f) :=
  isClosed_eq (heightProj d).continuous (hf.comp (paramProj d).continuous)

/-- The epigraph `epi(f) = {(θ, y) ∈ ℝ^(d + 1) | f(θ) ≤ y}` of a function `f : ℝ^d → ℝ`. -/
def epigraph (f : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {p | f (paramProj d p) ≤ heightProj d p}

/-- Definitional unfolding of `epigraph`. -/
theorem epigraph_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    epigraph f = {p | f (paramProj d p) ≤ heightProj d p} :=
  rfl

/-- Membership characterization for `epigraph f`. -/
@[simp]
theorem mem_epigraph_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin (d + 1))} :
    p ∈ epigraph f ↔ f (paramProj d p) ≤ heightProj d p :=
  Iff.rfl

/-- Point membership characterization for `(θ, y) ∈ epigraph f`. -/
theorem graphPt_mem_epigraph_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {y : ℝ} :
    graphPt d θ y ∈ epigraph f ↔ f θ ≤ y := by
  simp [epigraph]

/-- Every graph point lies in the epigraph. -/
theorem graph_subset_epigraph (f : EuclideanSpace ℝ (Fin d) → ℝ) : graph f ⊆ epigraph f :=
  fun _ hp ↦ (mem_graph_iff.mp hp).ge

/-- The epigraph of a continuous function `f : ℝ^d → ℝ` is closed in `ℝ^(d + 1)`. -/
theorem isClosed_epigraph {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IsClosed (epigraph f) :=
  isClosed_le (hf.comp (paramProj d).continuous) (heightProj d).continuous

/-- Continuity of the graph parameterization `θ ↦ (θ, f θ)` when `f` is continuous. -/
theorem continuous_graph_embed {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    Continuous (fun θ ↦ graphPt d θ (f θ)) :=
  (euclidProdEquiv d).continuous.comp
    ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin d)) ℝ).comp
      (continuous_id.prodMk hf))

/-- Canonical homeomorphism between parameter space `ℝ^d` and `graph f` for continuous `f`. -/
noncomputable def graphHomeomorph {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    EuclideanSpace ℝ (Fin d) ≃ₜ graph f where
  toFun θ := ⟨graphPt d θ (f θ), graphPt_self_mem_graph f θ⟩
  invFun p := paramProj d p.1
  left_inv θ := by simp
  right_inv p := by
    ext1
    change graphPt d (paramProj d p.1) (f (paramProj d p.1)) = p.1
    rw [← mem_graph_iff.mp p.2, graphPt_paramProj_heightProj]
  continuous_toFun := (continuous_graph_embed hf).subtype_mk _
  continuous_invFun := (paramProj d).continuous.comp continuous_subtype_val

end GraphsAndEpigraphs

section MetricNotationLemmas

/-- Characterization of `Metric.hausdorffDist A B ≤ r` via mutual `ε`-thickenings for sets at
finite extended Hausdorff distance. -/
theorem hausdorffDist_le_iff_subset_thickening {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hfin : Metric.hausdorffEDist A B ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    Metric.hausdorffDist A B ≤ r ↔
      ∀ ε > r, A ⊆ Metric.thickening ε B ∧ B ⊆ Metric.thickening ε A := by
  constructor
  · intro h ε hε
    have hlt : Metric.hausdorffDist A B < ε := h.trans_lt hε
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rcases Metric.exists_dist_lt_of_hausdorffDist_lt hx hlt hfin with ⟨y, hy, hxy⟩
      exact Metric.mem_thickening_iff.mpr ⟨y, hy, hxy⟩
    · rcases Metric.exists_dist_lt_of_hausdorffDist_lt' hy hlt hfin with ⟨x, hx, hxy⟩
      exact Metric.mem_thickening_iff.mpr ⟨x, hx, dist_comm x y ▸ hxy⟩
  · intro h
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hε' : r < r + ε / 2 := by linarith
    rcases h (r + ε / 2) hε' with ⟨hAB, hBA⟩
    have hd : Metric.hausdorffDist A B ≤ r + ε / 2 := by
      refine Metric.hausdorffDist_le_of_mem_dist (by linarith) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · rcases Metric.mem_thickening_iff.mp (hAB hx) with ⟨y, hy, hxy⟩
        exact ⟨y, hy, hxy.le⟩
      · rcases Metric.mem_thickening_iff.mp (hBA hy) with ⟨x, hx, hxy⟩
        exact ⟨x, hx, hxy.le⟩
    linarith

/-- Two graphs `graph g` and `graph f` have finite extended Hausdorff distance if and only if
each is contained in an `ε`-tubular neighborhood `Metric.thickening ε` of the other for some
`ε > 0`. -/
theorem hausdorffEDist_graph_lt_top_iff {d : ℕ} (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    Metric.hausdorffEDist (graph g) (graph f) < ⊤ ↔
      ∃ ε > 0, graph g ⊆ Metric.thickening ε (graph f) ∧
        graph f ⊆ Metric.thickening ε (graph g) := by
  constructor
  · intro hlt
    have hne : Metric.hausdorffEDist (graph g) (graph f) ≠ ⊤ := hlt.ne
    set r := Metric.hausdorffDist (graph g) (graph f)
    have hr_lt : r < r + 1 := lt_add_one r
    have hr_pos : 0 < r + 1 := by
      linarith [Metric.hausdorffDist_nonneg (s := graph g) (t := graph f)]
    exact ⟨r + 1, hr_pos,
      (hausdorffDist_le_iff_subset_thickening hne Metric.hausdorffDist_nonneg).mp le_rfl (r + 1)
        hr_lt⟩
  · rintro ⟨ε, hε, hgf, hfg⟩
    have hle : Metric.hausdorffEDist (graph g) (graph f) ≤ ENNReal.ofReal ε := by
      refine Metric.hausdorffEDist_le_of_mem_edist (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · rcases Metric.mem_thickening_iff.mp (hgf hx) with ⟨y, hy, hxy⟩
        exact ⟨y, hy, edist_dist x y ▸ ENNReal.ofReal_le_ofReal hxy.le⟩
      · rcases Metric.mem_thickening_iff.mp (hfg hy) with ⟨x, hx, hyx⟩
        exact ⟨x, hx, edist_dist y x ▸ ENNReal.ofReal_le_ofReal hyx.le⟩
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

end MetricNotationLemmas

end Papers.arxiv_2505_19527
